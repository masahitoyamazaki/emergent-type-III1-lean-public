import EmergentSpaceTime.Dilation
import EmergentSpaceTime.Spectrum

namespace EmergentSpaceTime
open MeasureTheory Filter
noncomputable section
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

theorem evolve_add (sign s t : ℝ) (f : Waves K) :
    evolve sign s (evolve sign t f) = evolve sign (s+t) f := by
  apply Lp.ext
  filter_upwards [evolve_ae sign s (evolve sign t f), evolve_ae sign t f,
    evolve_ae sign (s+t) f] with y a b c
  rw [a,b,c,smul_smul]
  simp only [phase, add_mul, Complex.ofReal_add, Complex.exp_add]

theorem evolve_zero (sign : ℝ) (f : Waves K) : evolve sign 0 f = f := by
  apply Lp.ext
  filter_upwards [evolve_ae sign 0 f] with y a
  simp [a,phase]

def timeUnitary (sign t : ℝ) : Waves K ≃ₗᵢ[ℂ] Waves K where
  toFun := evolve sign t
  invFun := evolve sign (-t)
  left_inv f := by rw [evolve_add, neg_add_cancel, evolve_zero]
  right_inv f := by rw [evolve_add, add_neg_cancel, evolve_zero]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [evolve_ae sign t (f+g), evolve_ae sign t f, evolve_ae sign t g,
      Lp.coeFn_add f g, Lp.coeFn_add (evolve sign t f) (evolve sign t g)] with y a b c d e
    simp only [a,d,e,Pi.add_apply,b,c,smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [evolve_ae sign t (c • f), evolve_ae sign t f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (evolve sign t f)] with y a b d e
    simp only [a,d,e,Pi.smul_apply,b, RingHom.id_apply, smul_comm (phase sign t y) c]
  norm_map' f := by
    have eq : ∀ᵐ y : ℝ, ‖evolve sign t f y‖ = ‖f y‖ := by
      filter_upwards [evolve_ae sign t f] with y h
      simp [h, norm_smul, phase, Complex.norm_exp]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (eq.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (eq.mono fun _ h => h.ge))

variable {I R H : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A direct sum over energy signs. The group homomorphism is the
standard second quantization functor on the tracial representation. -/
structure Lift (I K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K]
    {g : GNS R H} (F : FreeFlow g) where
  sign : I → ℝ
  γ : (I → Waves K ≃ₗᵢ[ℂ] Waves K) →* (R ≃⋆ₐ[ℂ] R)
  time : ∀ t x, γ (fun i => timeUnitary (sign i) t) x = F.α t x

namespace Lift
variable {g : GNS R H} {F : FreeFlow g} (L : Lift I K F)
def scale (s : ℝ) := L.γ (fun _ => V s)
theorem scale_zero : L.scale 0 = 1 := by
  have e : (fun _ : I => (V 0 : Waves K ≃ₗᵢ[ℂ] Waves K)) = 1 := by
    funext i
    apply LinearIsometryEquiv.ext
    intro f
    exact shift_zero f
  unfold scale
  rw [e, map_one]

theorem scale_add (s t : ℝ) : L.scale (s+t) = L.scale s * L.scale t := by
  unfold scale
  rw [← map_mul]
  congr 1
  funext i
  apply LinearIsometryEquiv.ext
  intro f
  exact (shift_add s t f).symm

theorem covariance (s t : ℝ) (x : R) :
    L.scale s (F.α t x) = F.α (Real.exp (2*s)*t) (L.scale s x) := by
  let v : I → Waves K ≃ₗᵢ[ℂ] Waves K := fun _ => V s
  let u : ℝ → I → Waves K ≃ₗᵢ[ℂ] Waves K := fun r i => timeUnitary (L.sign i) r
  have e : v * u t = u (Real.exp (2*s)*t) * v := by
    funext i
    apply LinearIsometryEquiv.ext
    intro f
    exact V_time (L.sign i) s t f
  have h := congrArg L.γ e
  rw [map_mul,map_mul] at h
  rw [← L.time, ← L.time]
  exact congrArg (fun a : R ≃⋆ₐ[ℂ] R => a x) h
end Lift
end
end EmergentSpaceTime
