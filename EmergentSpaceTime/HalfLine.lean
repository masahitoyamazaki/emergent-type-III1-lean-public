import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Tactic.Linarith

namespace EmergentSpaceTime.HalfLine
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Schur's lemma for the pure vacuum supplies the scalar commutant.
The bicommutant calculation uses mathlib's concrete von Neumann algebra. -/
theorem global (A : VonNeumannAlgebra H)
    (irreducible : ∀ y ∈ A.commutant, ∃ c : ℂ, y = c • (1 : H →L[ℂ] H)) :
    (A : Set (H →L[ℂ] H)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  change x ∈ A
  rw [← A.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  obtain ⟨c,rfl⟩ := irreducible y hy
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Strict separation of the closures is what the split theorem needs. -/
theorem separated {a b : ℝ} (hb : b < 0) :
    Disjoint (Set.Icc a b) (Set.Icc (-b) (-a)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  linarith [hx.2,hy.1]

/-- Chiral net result, split property and stability under tensor products
are supplied separately. Objects denote isomorphism classes of algebras. -/
theorem diamond {Obj : Type*} (net diamondAlg : ℝ → ℝ → Obj)
    (tensor : Obj → Obj → Obj) (hyperIII : Obj)
    (chiral : ∀ a b, a < b → net a b = hyperIII)
    (split : ∀ a b, a < b → b < 0 → Disjoint (Set.Icc a b) (Set.Icc (-b) (-a)) →
      diamondAlg a b = tensor (net a b) (net (-b) (-a)))
    (stable : tensor hyperIII hyperIII = hyperIII)
    {a b : ℝ} (hab : a < b) (hb : b < 0) : diamondAlg a b = hyperIII := by
  rw [split a b hab hb (separated hb), chiral a b hab, chiral _ _ (neg_lt_neg hab), stable]
end EmergentSpaceTime.HalfLine
