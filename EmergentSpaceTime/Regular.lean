import EmergentSpaceTime.Base
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Basic

namespace EmergentSpaceTime
open MeasureTheory
noncomputable section

variable {H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def W (U : ℝ → H ≃ₗᵢ[ℂ] H) (s : ℝ) (f : ℝ → H) (r : ℝ) : H :=
  Real.exp (-s) • U s (f (Real.exp (-2*s)*r))

def translate (t : ℝ) (f : ℝ → H) (r : ℝ) := f (r-t)
def regular (ρ : R → H →L[ℂ] H) (α : ℝ → R → R)
    (x : R) (f : ℝ → H) (r : ℝ) := ρ (α (-r) x) (f r)

variable (U : ℝ → H ≃ₗᵢ[ℂ] H)
theorem W_zero (h : ∀ x, U 0 x = x) (f : ℝ → H) : W U 0 f = f := by
  ext r
  simp [W,h]

theorem W_add (h : ∀ s t x, U (s+t) x = U s (U t x))
    (s t : ℝ) (f : ℝ → H) : W U (s+t) f = W U s (W U t f) := by
  funext r
  unfold W
  rw [neg_add, Real.exp_add, mul_add, Real.exp_add, h, mul_smul,
      show Real.exp (-2*s)*Real.exp (-2*t)*r =
        Real.exp (-2*t)*(Real.exp (-2*s)*r) by ring]
  simp only [← Complex.coe_smul, map_smul]

theorem W_integral (s : ℝ) (f : ℝ → H) :
    (∫ t : ℝ, ‖W U s f t‖^2) = ∫ t : ℝ, ‖f t‖^2 := by
  simp only [W, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    LinearIsometryEquiv.norm_map, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => ‖f t‖^2),
    abs_of_pos (inv_pos.mpr (Real.exp_pos _)), smul_eq_mul,
    show Real.exp (-s)^2 = Real.exp (-2*s) by
      rw [sq, ← Real.exp_add]; congr 1; ring,
    ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

theorem cancel_scale (s : ℝ) : Real.exp (-2*s) * Real.exp (2*s) = 1 := by
  rw [← Real.exp_add, show -2*s+2*s = 0 by ring, Real.exp_zero]

theorem W_translate (s t : ℝ) (f : ℝ → H) :
    W U s (translate t f) = translate (Real.exp (2*s)*t) (W U s f) := by
  funext r
  simp only [W, translate]
  rw [mul_sub, ← mul_assoc, cancel_scale, one_mul]

theorem W_regular (ρ : R → H →L[ℂ] H) (α β : ℝ → R → R)
    (impl : ∀ s x v, U s (ρ x v) = ρ (β s x) (U s v))
    (ax : ∀ s t x, β s (α t x) = α (Real.exp (2*s)*t) (β s x))
    (s : ℝ) (x : R) (f : ℝ → H) :
    W U s (regular ρ α x f) = regular ρ α (β s x) (W U s f) := by
  funext r
  unfold regular W
  rw [impl, ax, mul_neg, ← mul_assoc, mul_comm (Real.exp (2*s)), cancel_scale, one_mul]
  simp only [← Complex.coe_smul, map_smul]

/-- Passing from generators to the bicommutant uses no topology. -/
def commutes {B : Type*} [Mul B] (S : Set B) : Set B := {x | ∀ y ∈ S, x*y = y*x}

theorem normalize {B : Type*} [Ring B] (S : Set B) (θ : B ≃+* B)
    (maps : ∀ x ∈ S, θ x ∈ S) (x : B) (hx : x ∈ commutes (commutes S)) :
    θ x ∈ commutes (commutes S) := by
  intro y hy
  have h : θ.symm y ∈ commutes S := by
    intro z hz
    apply θ.injective
    simp only [map_mul, RingEquiv.apply_symm_apply]
    exact hy _ (maps z hz)
  simpa using congrArg θ (hx _ h)

/-- Stone functional calculus, in the group picture. Intervals are
[0,r]. The group t ↦ λ(ct) has generator cH. -/
theorem interval_scale {B : Type*} (lam : ℝ → B) (θ : ℝ → B → B)
    (proj : (ℝ → B) → ℝ → B)
    (natural : ∀ s r, θ s (proj lam r) = proj (θ s ∘ lam) r)
    (rescale : ∀ c : ℝ, 0 < c → ∀ r, proj (fun t => lam (c*t)) r = proj lam (r/c))
    (action : ∀ s t, θ s (lam t) = lam (Real.exp (2*s)*t)) (s : ℝ) :
    θ s (proj lam 1) = proj lam (Real.exp (-2*s)) := by
  have e : θ s ∘ lam = fun t => lam (Real.exp (2*s)*t) := funext (action s)
  rw [natural, e, rescale _ (Real.exp_pos _), one_div, ← Real.exp_neg, neg_mul]

end
end EmergentSpaceTime
