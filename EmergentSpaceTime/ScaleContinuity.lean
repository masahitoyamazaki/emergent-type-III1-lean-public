import EmergentSpaceTime.QuasiFree
import EmergentSpaceTime.LogRegular

namespace EmergentSpaceTime
open Matrix Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {R H E I K : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  {α : ℝ → R → R} {words : Set R} {ν : ℝ} {g : GNS R H}

/-- Finite direct sum of spectral sign channels, using the product
topology in the spectral coordinates. -/
theorem spectral_strong (coord : E ≃ₜ (I → Waves K)) (v : ℝ → E ≃ₗᵢ[ℂ] E)
    (law : ∀ s f i, coord (v s f) i = V s (coord f i)) (f : E) :
    Continuous fun s => v s f := by
  have h : Continuous (fun s => coord (v s f)) := by
    apply continuous_pi
    intro i
    simp only [law]
    exact V_continuous _
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using coord.symm.continuous.comp h

theorem scale_strong (d : Dynamics g α words) (m : Modes E α words)
    (q : QuasiFree g m ν)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (v : ℝ → E ≃ₗᵢ[ℂ] E)
    (strong : ∀ f, Continuous fun s => v s f)
    (impl : ∀ s n f h, U s (g.J (m.word n f h)) =
      g.J (m.word n (v s ∘ f) (v s ∘ h))) (x : H) :
    Continuous fun s => U s x := by
  have word : ∀ a ∈ words, Continuous fun t => U t (g.J a) := by
    intro a ha
    obtain ⟨n,f,h,rfl⟩ := m.cover a ha
    apply continuous_iff_continuousAt.mpr
    intro t
    have cc : Continuous fun s => ⟪U s (g.J (m.word n f h)),U t (g.J (m.word n f h))⟫_ℂ := by
      simp only [impl, g.ip, q.adj, q.wick]
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      cases i <;> cases j <;>
        simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
          two, of_apply,Function.comp_apply] <;> fun_prop
    have c : Continuous fun s => dist (U s (g.J (m.word n f h))) (U t (g.J (m.word n f h))) ^ 2 := by
      simp only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map]
      exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp cc))).add
        continuous_const
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.sqrt_sq dist_nonneg,dist_self,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero]
      using c.sqrt.tendsto t
  have poly : ∀ y ∈ Submodule.span ℂ (g.J '' words), Continuous fun t => U t y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a,ha,rfl⟩ := hy; exact word a ha
    | zero => simp only [map_zero]; exact continuous_const
    | add a b _ _ ia ib => simp only [map_add]; exact ia.add ib
    | smul c a _ ia => simp only [map_smul]; exact continuous_const.smul ia
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (d.dense x) _ hp
  filter_upwards [Metric.tendsto_nhds.mp ((poly y hy).tendsto t) _ hp] with s hs
  have h₁ := dist_triangle (U s x) (U s y) (U t x)
  have h₂ := dist_triangle (U s y) (U t y) (U t x)
  rw [(U s).isometry.dist_eq] at h₁
  rw [(U t).isometry.dist_eq, dist_comm y x] at h₂
  change dist (U s x) (U t x) < ε
  linarith

theorem regular_strong (d : Dynamics g α words) (m : Modes E α words)
    (q : QuasiFree g m ν) (coord : E ≃ₜ (I → Waves K))
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (v : ℝ → E ≃ₗᵢ[ℂ] E)
    (law : ∀ s f i, coord (v s f) i = V s (coord f i))
    (impl : ∀ s n f h, U s (g.J (m.word n f h)) =
      g.J (m.word n (v s ∘ f) (v s ∘ h))) (ξ : Waves H) :
    Continuous (fun s => logW U s ξ) :=
  logW_strong U (scale_strong d m q U v (spectral_strong coord v law) impl) ξ
end
end EmergentSpaceTime
