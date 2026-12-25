import EmergentSpaceTime.GNS
import Mathlib.Analysis.Fourier.FourierTransform

namespace EmergentSpaceTime
open Filter Topology MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section

theorem continuous_fourier_density (f : ℝ → ℂ) : Continuous (fourier f) := by
  have cont : Continuous fun p : ℝ × ℝ => LinearMap.mul ℝ ℝ p.1 p.2 :=
    continuous_fst.mul continuous_snd
  by_cases hf : Integrable f
  · exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar cont hf
  have he : fourier f = fun _ => 0 := by
    funext t
    exact integral_undef (mt
      (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar cont t).mp hf)
  rw [he]
  exact continuous_const

theorem Wick.continuous {c : ℝ → ℂ} {a b : ℂ} (w : Wick c a b) :
    Continuous c := by
  obtain ⟨m,n,A,D,F,G,_,_,hc⟩ := w
  rw [funext hc]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  cases i <;> cases j
  · exact continuous_const
  · exact continuous_fourier_density _
  · exact continuous_fourier_density _
  · exact continuous_const

variable {R H : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g : GNS R H}

theorem FreeFlow.word_continuous (F : FreeFlow g) (a : R) (ha : a ∈ F.words) :
    Continuous fun t => F.U t (g.J a) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have eq (s : ℝ) : ⟪F.U s (g.J a), F.U t (g.J a)⟫_ℂ =
      g.τ (star a * F.α (t-s) a) := by
    calc
      _ = ⟪F.U s (g.J a), F.U s (F.U (t-s) (g.J a))⟫_ℂ := by
        rw [F.implements (t-s),F.implements s (F.α _ _),← F.add,
          show s+(t-s) = t by ring,F.implements t]
      _ = _ := by rw [LinearIsometryEquiv.inner_map_map,F.implements,g.ip]
  have cont : Continuous (fun s => dist (F.U s (g.J a)) (F.U t (g.J a)) ^ 2) := by
    simp only [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),LinearIsometryEquiv.norm_map,eq]
    have h := (F.wick a ha a ha).continuous.comp
      (show Continuous (fun s : ℝ => t-s) by fun_prop)
    exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp h))).add
      continuous_const
  have h := (cont.sqrt.tendsto t)
  simpa only [Real.sqrt_sq dist_nonneg,dist_self, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero] using h

theorem FreeFlow.strong (F : FreeFlow g) (x : H) :
    Continuous (fun t => F.U t x) := by
  have poly : ∀ y ∈ Submodule.span ℂ (g.J '' F.words), Continuous fun t => F.U t y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a,ha,rfl⟩ := hy; exact F.word_continuous a ha
    | zero => simp only [map_zero]; exact continuous_const
    | add a b _ _ ia ib => simp only [map_add]; exact ia.add ib
    | smul c a _ ia => simp only [map_smul]; exact continuous_const.smul ia
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (F.dense x) _ hp
  filter_upwards [Metric.tendsto_nhds.mp ((poly y hy).tendsto t) _ hp] with s hs
  have h₁ := dist_triangle (F.U s x) (F.U s y) (F.U t x)
  have h₂ := dist_triangle (F.U s y) (F.U t y) (F.U t x)
  rw [(F.U s).isometry.dist_eq] at h₁
  rw [(F.U t).isometry.dist_eq, dist_comm y x] at h₂
  change dist (F.U s x) (F.U t x) < ε
  linarith

end
end EmergentSpaceTime
