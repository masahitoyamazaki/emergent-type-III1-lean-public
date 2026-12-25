import EmergentSpaceTime.Regular
import EmergentSpaceTime.Dilation
import Mathlib.MeasureTheory.Function.L2Space

namespace EmergentSpaceTime
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def fibre (u : H ≃ₗᵢ[ℂ] H) : Waves H →L[ℂ] Waves H :=
  u.toLinearIsometry.toContinuousLinearMap.compLpL 2 volume

theorem fibre_ae (u : H ≃ₗᵢ[ℂ] H) (f : Waves H) :
    ∀ᵐ y : ℝ, fibre u f y = u (f y) :=
  u.toLinearIsometry.toContinuousLinearMap.coeFn_compLp f

theorem fibre_norm (u : H ≃ₗᵢ[ℂ] H) (f : Waves H) : ‖fibre u f‖ = ‖f‖ := by
  have h : ∀ᵐ y : ℝ, ‖fibre u f y‖ = ‖f y‖ := by
    filter_upwards [fibre_ae u f] with y hy
    rw [hy,u.norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge))

variable (U : ℝ → H ≃ₗᵢ[ℂ] H)

theorem fibre_continuous (strong : ∀ x, Continuous fun s => U s x) (f : Waves H) :
    Continuous (fun s => fibre (U s) f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let b := fun (s y : ℝ) => ⟪U s (f y), U t (f y)⟫_ℂ
  have hb : Continuous (fun s => ∫ y : ℝ, b s y) := by
    apply continuous_of_dominated (bound := fun y => ‖f y‖^2)
    · intro s
      exact ((U s).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).inner
        ((U t).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    · intro s
      apply Eventually.of_forall
      intro y
      simpa only [b, LinearIsometryEquiv.norm_map, sq] using
        norm_inner_le_norm (𝕜 := ℂ) (U s (f y)) (U t (f y))
    · exact (Lp.memLp f).integrable_norm_pow (p := 2) (by decide)
    · exact Eventually.of_forall fun y => (strong (f y)).inner continuous_const
  have eq (s : ℝ) : ⟪fibre (U s) f, fibre (U t) f⟫_ℂ = ∫ y : ℝ, b s y := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [fibre_ae (U s) f,fibre_ae (U t) f] with y hs ht
    rw [hs,ht]
  have c : Continuous (fun s => dist (fibre (U s) f) (fibre (U t) f) ^ 2) := by
    simp only [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),fibre_norm,eq]
    exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp hb))).add
      continuous_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq dist_nonneg,dist_self,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero]
    using c.sqrt.tendsto t

/-- W on each sign of the time variable, in y = log |t| coordinates. -/
def logW (s : ℝ) : Waves H →L[ℂ] Waves H :=
  (fibre (U s)).comp (shift (-s)).toContinuousLinearMap

theorem logW_ae (s : ℝ) (f : Waves H) :
    ∀ᵐ y : ℝ, logW U s f y = U s (f (y+2*(-s))) := by
  filter_upwards [fibre_ae (U s) (shift (-s) f),shift_ae (-s) f] with y h k
  exact h.trans (congrArg (U s) k)

theorem logW_norm (s : ℝ) (f : Waves H) : ‖logW U s f‖ = ‖f‖ :=
  (fibre_norm _ (shift (-s) f)).trans ((shift (-s)).norm_map f)

theorem logW_add (group : ∀ s t x, U (s+t) x = U s (U t x))
    (s t : ℝ) (f : Waves H) : logW U s (logW U t f) = logW U (s+t) f := by
  apply Lp.ext
  filter_upwards [logW_ae U s (logW U t f),logW_ae U (s+t) f,
    (measurePreserving_add_right volume (2*(-s))).quasiMeasurePreserving.ae
      (logW_ae U t f)] with y h k l
  rw [h,l,k,group,neg_add,mul_add,add_assoc]

theorem logW_strong (strong : ∀ x, Continuous fun s => U s x) (f : Waves H) :
    Continuous fun s => logW U s f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have a : Continuous (fun s : ℝ => dist (V (-s) f) (V (-t) f)) :=
    ((V_continuous f).comp continuous_neg).dist continuous_const
  have b := (fibre_continuous U strong (V (-t) f)).dist
    (continuous_const (y := fibre (U t) (V (-t) f)))
  refine squeeze_zero (g := fun s => dist (V (-s) f) (V (-t) f) +
    dist (fibre (U s) (V (-t) f)) (fibre (U t) (V (-t) f))) (fun _ => dist_nonneg) ?_ ?_
  · intro s
    have h := dist_triangle (logW U s f) (fibre (U s) (V (-t) f)) (logW U t f)
    have e : dist (logW U s f) (fibre (U s) (V (-t) f)) = dist (V (-s) f) (V (-t) f) := by
      change dist (fibre (U s) (V (-s) f)) _ = _
      rw [dist_eq_norm, ← map_sub, fibre_norm, ← dist_eq_norm]
    rw [e] at h
    exact h
  · simpa only [dist_self,add_zero] using (a.add b).tendsto t

theorem logW_formula (σ s : ℝ) (f : ℝ → H) (y : ℝ) :
    Real.exp (y/2) • W U s f (σ * Real.exp y) =
      U s (Real.exp ((y-2*s)/2) • f (σ * Real.exp (y-2*s))) := by
  unfold W
  rw [show Real.exp (-2*s)*(σ * Real.exp y) = σ * Real.exp (y-2*s) by
        rw [sub_eq_add_neg,Real.exp_add,neg_mul]; ring,
      smul_smul, ← Real.exp_add, show y/2 + -s = (y-2*s)/2 by ring]
  simp only [← Complex.coe_smul,map_smul]
end
end EmergentSpaceTime
