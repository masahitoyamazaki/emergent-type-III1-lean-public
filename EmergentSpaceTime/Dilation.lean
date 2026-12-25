import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

namespace EmergentSpaceTime
open MeasureTheory Filter
noncomputable section

/-- Logarithmic spectral coordinate y = log |E|. Use one copy for
the half-line, two copies (sign ±1) for the full line. -/
abbrev Waves (K : Type*) [NormedAddCommGroup K] := Lp K 2 (volume : Measure ℝ)
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

def shift (s : ℝ) : Waves K →ₗᵢ[ℂ] Waves K :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume (2*s))

theorem shift_ae (s : ℝ) (f : Waves K) :
    ∀ᵐ y : ℝ, shift s f y = f (y+2*s) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume (2*s))

theorem shift_zero (f : Waves K) : shift 0 f = f := by
  apply Lp.ext
  filter_upwards [shift_ae 0 f] with y h
  simpa using h

theorem shift_add (s t : ℝ) (f : Waves K) : shift s (shift t f) = shift (s+t) f := by
  apply Lp.ext
  filter_upwards [shift_ae s (shift t f), shift_ae (s+t) f,
    (measurePreserving_add_right volume (2*s)).quasiMeasurePreserving.ae (shift_ae t f)]
    with y h k l
  rw [h, l, k, mul_add, add_assoc]

def V (s : ℝ) : Waves K ≃ₗᵢ[ℂ] Waves K :=
  { shift s with
    invFun := shift (-s)
    left_inv := fun f => by change shift (-s) (shift s f) = f; rw [shift_add, neg_add_cancel, shift_zero]
    right_inv := fun f => by change shift s (shift (-s) f) = f; rw [shift_add, add_neg_cancel, shift_zero] }

theorem V_continuous (f : Waves K) : Continuous (fun s : ℝ => V s f) := by
  let tr : ℝ → C(ℝ, ℝ) := fun s => ⟨fun y => y + 2*s, by fun_prop⟩
  have ht : Continuous tr := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2 + 2*p.1)
    fun_prop
  exact (continuous_const (y := f)).compMeasurePreservingLp ht
    (fun s => measurePreserving_add_right volume (2*s)) (by norm_num)

def energy (sign y : ℝ) := sign * Real.exp y

theorem energy_scale (sign s y : ℝ) :
    energy sign (y+2*s) = Real.exp (2*s) * energy sign y := by
  unfold energy
  rw [Real.exp_add]
  ring

/-- Graph formulation keeps the domain of the unbounded multiplier explicit. -/
def graphH (sign : ℝ) (f g : Waves K) :=
  ∀ᵐ y : ℝ, g y = (energy sign y : ℂ) • f y

theorem V_h (sign s : ℝ) (f g : Waves K) (h : graphH sign f g) :
    ∀ᵐ y : ℝ, V s g y = (Real.exp (2*s) : ℂ) • ((energy sign y : ℂ) • V s f y) := by
  change ∀ᵐ y : ℝ, shift s g y = _ • (_ • shift s f y)
  filter_upwards [shift_ae s f, shift_ae s g,
    (measurePreserving_add_right volume (2*s)).quasiMeasurePreserving.ae h]
    with y hf hg e
  rw [hg, e, energy_scale, Complex.ofReal_mul, mul_smul, hf]

def phase (sign t y : ℝ) : ℂ := Complex.exp ((t * energy sign y : ℝ) * Complex.I)

theorem phase_mem (sign t : ℝ) (f : Waves K) :
    MemLp (fun y => phase sign t y • f y) 2 volume := by
  have hc : Continuous (phase sign t) := by unfold phase energy; fun_prop
  apply (Lp.memLp f).of_le (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
  exact Eventually.of_forall fun y => by simp [norm_smul, phase, Complex.norm_exp]

def evolve (sign t : ℝ) (f : Waves K) : Waves K := (phase_mem sign t f).toLp _

theorem evolve_ae (sign t : ℝ) (f : Waves K) :
    ∀ᵐ y : ℝ, evolve sign t f y = phase sign t y • f y :=
  (phase_mem sign t f).coeFn_toLp

theorem V_time (sign s t : ℝ) (f : Waves K) :
    V s (evolve sign t f) = evolve sign (Real.exp (2*s)*t) (V s f) := by
  change shift s _ = evolve _ _ (shift s f)
  apply Lp.ext
  filter_upwards [shift_ae s (evolve sign t f), shift_ae s f,
    (measurePreserving_add_right volume (2*s)).quasiMeasurePreserving.ae (evolve_ae sign t f),
    evolve_ae sign (Real.exp (2*s)*t) (shift s f)] with y h k l r
  rw [h, l, r, k]
  unfold phase
  rw [energy_scale, show t * (Real.exp (2*s) * energy sign y) =
    Real.exp (2*s) * t * energy sign y by ring]
end
end EmergentSpaceTime
