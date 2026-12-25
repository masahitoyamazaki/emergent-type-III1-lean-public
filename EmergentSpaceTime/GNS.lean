import EmergentSpaceTime.Mixing
import EmergentSpaceTime.Finite

namespace EmergentSpaceTime
open Topology Filter
open scoped InnerProductSpace
noncomputable section
variable {R H : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Tracial GNS data, with the operator norm and L² norm on different types. -/
structure GNS (R H : Type*) [Ring R] [StarRing R] [Algebra ℂ R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  τ : R → ℂ
  J : R →ₗ[ℂ] H
  inj : Function.Injective J
  normed : τ 1 = 1
  cyclic : ∀ a b, τ (a*b) = τ (b*a)
  ip : ∀ x y, ⟪J x, J y⟫_ℂ = τ (star x * y)

namespace GNS
variable (g : GNS R H)
theorem left (x : R) : ⟪g.J 1, g.J x⟫_ℂ = g.τ x := by simp [g.ip]
theorem right (x : R) : ⟪g.J x, g.J 1⟫_ℂ = star (g.τ x) := by
  rw [Complex.star_def, ← g.left, inner_conj_symm]

theorem variance_zero (x : R) (h : g.τ (star x*x) = star (g.τ x)*g.τ x) :
    x = algebraMap ℂ R (g.τ x) := by
  apply g.inj
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← sub_eq_zero,
    ← inner_self_eq_zero (𝕜 := ℂ)]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right,
    inner_smul_right, inner_smul_left, inner_smul_left, g.right, g.left, g.left,
    g.normed, g.ip, h, starRingEnd_apply]
  ring

/-- The finite-dimensional blocks are represented without a kernel.
Only the Gram matrix of the GNS embedding is required. -/
theorem local_inj {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) {d : ℕ}
    (ι : Blocks d →ₗ[ℂ] R)
    (gram : ∀ a, g.τ (star (ι a) * ι a) = state ν (star a * a)) :
    Function.Injective ι := by
  intro a b h
  apply sub_eq_zero.mp
  apply state_faithful hν
  rw [← gram, ← g.ip, map_sub, h, sub_self, map_zero, inner_zero_left]

theorem infinite {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (ι : ∀ d, Blocks d →ₗ[ℂ] R)
    (gram : ∀ d a, g.τ (star (ι d a) * ι d a) = state ν (star a * a)) :
    ¬ Module.Finite ℂ R := by
  intro hf
  let d := Module.finrank ℂ R + 1
  let L : (Fin (d.choose 1) → ℂ) →ₗ[ℂ] Blocks d :=
    (LinearMap.single ℂ (fun j => Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ) 1).comp
      (Matrix.diagonalLinearMap (Fin (d.choose 1)) ℂ ℂ)
  have hi : Function.Injective L := by
    intro a b h
    funext i
    have e := congrArg (fun M : Blocks d => M 1 i i) h
    simpa [L] using e
  have e := LinearMap.finrank_le_finrank_of_injective
    (f := (ι d).comp L) ((g.local_inj hν _ (gram d)).comp hi)
  simp [d] at e
end GNS

/-- Spectral and Wick inputs for the charge-zero GNS representation. -/
structure FreeFlow (g : GNS R H) where
  α : ℝ → R → R
  zero : ∀ x, α 0 x = x
  add : ∀ s t x, α (s+t) x = α s (α t x)
  U : ℝ → H ≃ₗᵢ[ℂ] H
  implements : ∀ t x, U t (g.J x) = g.J (α t x)
  words : Set R
  dense : Dense (Submodule.span ℂ (g.J '' words) : Set H)
  wick : ∀ x ∈ words, ∀ y ∈ words,
    Wick (fun t => g.τ (star x * α t y)) (star (g.τ x)) (g.τ y)

namespace FreeFlow
variable {g : GNS R H} (F : FreeFlow g)

theorem mix (x y : R) :
    Tendsto (fun t => g.τ (star x * F.α t y)) (cocompact ℝ)
      (𝓝 (star (g.τ x) * g.τ y)) := by
  have w : ∀ a ∈ g.J '' F.words, ∀ b ∈ g.J '' F.words,
      Wick (fun t => ⟪a, F.U t b⟫_ℂ) ⟪a, g.J 1⟫_ℂ ⟪g.J 1, b⟫_ℂ := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    simp only [F.implements, g.right, g.left, g.ip]
    exact F.wick a ha b hb
  have h := mixing F.U (g.J 1) _ F.dense w (g.J x) (g.J y)
  simpa only [Mixing, F.implements, g.right, g.left, g.ip] using h

theorem diagonal (x : R) :
    Tendsto (fun t => g.τ (star x * F.α t x)) atTop (𝓝 (star (g.τ x)*g.τ x)) :=
  (F.mix x x).mono_left atTop_le_cocompact

theorem fixed (x : R) (h : ∀ t, F.α t x = x) :
    x = algebraMap ℂ R (g.τ x) :=
  ergodic F.α g.τ _ F.diagonal g.variance_zero x h

theorem outer_time (nontriv : ∃ y, y ≠ algebraMap ℂ R (g.τ y)) {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ v : Rˣ, ∀ x, F.α t x = (v : R) * x * (↑(v⁻¹) : R) :=
  outer F.α g.τ _ F.diagonal g.variance_zero F.zero F.add
    (Algebra.commutes (R := ℂ) (A := R)) nontriv ht

/-- Alternate proof of factoriality. Each finite word can be moved by
a finite-mode unitary (depending on both the word and t). No global
implementer in R is assumed. -/
theorem center (localMove : ∀ t, ∀ y ∈ F.words, ∃ v : Rˣ,
    F.α t y = (v : R)*y*(↑(v⁻¹) : R))
    (z : R) (central : ∀ b, z*b = b*z) : z = algebraMap ℂ R (g.τ z) := by
  have eq : ∀ y ∈ F.words, ⟪g.J z, g.J y⟫_ℂ = ⟪g.J (algebraMap ℂ R (g.τ z)), g.J y⟫_ℂ := by
    intro y hy
    rw [Algebra.algebraMap_eq_smul_one, map_smul, inner_smul_left, g.left, g.ip]
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      ((F.mix z y).mono_left atTop_le_cocompact)
    apply Eventually.of_forall
    intro t
    obtain ⟨v,hv⟩ := localMove t y hy
    have hz : star z * (v : R) = (v : R) * star z := by
      simpa using (congrArg star (central (star (v : R)))).symm
    change g.τ (star z * y) = g.τ (star z * F.α t y)
    rw [hv, ← mul_assoc, ← mul_assoc, hz, mul_assoc (v : R), g.cyclic _ (↑(v⁻¹) : R),
      ← mul_assoc, Units.inv_mul, one_mul]
  apply g.inj
  apply ext_inner_right ℂ
  intro x
  have h := isClosed_eq (show Continuous (fun y => ⟪g.J z,y⟫_ℂ) by fun_prop)
    (show Continuous (fun y => ⟪g.J (algebraMap ℂ R (g.τ z)),y⟫_ℂ) by fun_prop)
  refine closure_minimal ?_ h (F.dense x)
  intro y hy
  change ⟪g.J z,y⟫_ℂ = ⟪g.J (algebraMap ℂ R (g.τ z)),y⟫_ℂ
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨a,ha,rfl⟩ := hy; exact eq a ha
  | zero => simp
  | add a b _ _ ia ib => rw [inner_add_right, inner_add_right, ia, ib]
  | smul k a _ ia => rw [inner_smul_right, inner_smul_right, ia]
end FreeFlow
end
end EmergentSpaceTime
