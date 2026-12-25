import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing

namespace EmergentSpaceTime.Oscillator
open MeasureTheory
noncomputable section

/-- Equality on a common invariant core, e.g. endomorphisms of Schwartz space.
No commutation of x and p is used. -/
theorem rotate {B : Type*} [Ring B] [Algebra ℝ B] (x p : B) :
    let r := (Real.sqrt 2)⁻¹
    let X := r • (x+p)
    let P := r • (p-x)
    X*P + P*X = p*p - x*x := by
  dsimp
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, h, smul_mul_assoc,
    mul_smul_comm, smul_smul, h, ← smul_add]
  rw [show (x+p)*(p-x)+(p-x)*(x+p) = (2 : ℝ) • (p*p-x*x) by
    rw [two_smul]; noncomm_ring]
  exact inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) _

def logWave (σ : ℝ) (f : ℝ → ℂ) (y : ℝ) :=
  (Real.exp (y/2) : ℂ) * f (σ * Real.exp y)

def dilate (t : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  (Real.exp (t/2) : ℂ) * f (Real.exp t * x)

theorem intertwine (σ t : ℝ) (f : ℝ → ℂ) (y : ℝ) :
    logWave σ (dilate t f) y = logWave σ f (y+t) := by
  unfold logWave dilate
  rw [add_div,Real.exp_add,Real.exp_add,Complex.ofReal_mul,
    show Real.exp t * (σ * Real.exp y) = σ * (Real.exp y * Real.exp t) by ring,mul_assoc]

theorem log_norm (σ : ℝ) (f : ℝ → ℂ) :
    (∫ y : ℝ, ‖logWave σ f y‖^2) = ∫ x in Set.Ioi (0 : ℝ), ‖f (σ*x)‖^2 := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.univ)
    (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun x => ‖f (σ*x)‖^2)
  rw [Set.image_univ, Real.range_exp, setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [logWave, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_pow,smul_eq_mul]
  rw [sq (Real.exp (y/2)),← Real.exp_add,add_halves]

theorem log_inverse (σ : ℝ) (hs : σ^2 = 1) (g : ℝ → ℂ) :
    logWave σ (fun x => (Real.exp (Real.log (σ*x)/2) : ℂ)⁻¹ * g (Real.log (σ*x))) = g := by
  funext y
  simp only [logWave]
  rw [← mul_assoc σ, ← sq, hs, one_mul, Real.log_exp, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Real.exp_pos (y/2)).ne'), one_mul]

/-- The two parity eigenspaces of channel exchange are each a single
channel. The common factor 1/√2 gives the isometric normalization. -/
theorem parity {X : Type*} (ε : ℂ) (he : ε^2 = 1) (a b : X → ℂ) :
    (b,a) = (ε • a,ε • b) ↔ ∃ f : X → ℂ, (a,b) = (f,ε • f) := by
  constructor
  · intro h
    exact ⟨a,Prod.ext rfl (congrArg Prod.fst h)⟩
  · rintro ⟨f,h⟩
    have h1 : a = f := congrArg Prod.fst h
    have h2 : b = ε • f := congrArg Prod.snd h
    rw [h1,h2,smul_smul,← sq,he,one_smul]

theorem parity_norm (ε z : ℂ) (he : ‖ε‖ = 1) :
    ‖z / (Real.sqrt 2 : ℝ)‖^2 + ‖ε*z / (Real.sqrt 2 : ℝ)‖^2 = ‖z‖^2 := by
  rw [norm_div,norm_div,norm_mul,he,one_mul,div_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
  ring

end
end EmergentSpaceTime.Oscillator
