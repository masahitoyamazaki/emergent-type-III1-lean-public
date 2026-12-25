import EmergentSpaceTime.State

namespace EmergentSpaceTime
open Matrix
open scoped Kronecker
noncomputable section
variable {d : ℕ}

theorem restrict_mul (m n : ℕ) (a b : Blocks d) :
    restrictN m n (a*b) = restrictN m n a * restrictN m n b := by
  unfold restrictN
  rw [← blockDiagonal'_mul]
  simp only [Pi.mul_apply, ← mul_kronecker_mul, mul_one]

theorem restrict_one (m n d : ℕ) : restrictN m n (1 : Blocks d) = 1 := by
  unfold restrictN
  simp only [Pi.one_apply, one_kronecker_one]
  exact blockDiagonal'_one

theorem restrict_star (m n : ℕ) (a : Blocks d) :
    restrictN m n (star a) = star (restrictN m n a) := by
  unfold restrictN
  simp only [Pi.star_apply, star_eq_conjTranspose, blockDiagonal'_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one]

theorem next_one (d : ℕ) : nextBlock (1 : Blocks d) = 1 := by
  funext n
  let e : Sector (d+1) n d ≃ Fin ((d+1).choose n) :=
    Fintype.equivFinOfCardEq (sector_dim (Nat.le_succ d) n)
  exact (congrArg (reindexAlgEquiv ℂ ℂ e) (restrict_one (d+1) n d)).trans (map_one _)

theorem next_smul (c : ℂ) (a : Blocks d) :
    nextBlock (c • a) = c • nextBlock a := by
  funext n
  let e : Sector (d+1) n d ≃ Fin ((d+1).choose n) :=
    Fintype.equivFinOfCardEq (sector_dim (Nat.le_succ d) n)
  have he : restrictN (d+1) n (c • a) = c • restrictN (d+1) n a := by
    unfold restrictN
    rw [← blockDiagonal'_smul]
    simp only [Pi.smul_apply, smul_kronecker]
    rfl
  exact (congrArg (reindexAlgEquiv ℂ ℂ e) he).trans (map_smul _ _ _)

def pascal (d : ℕ) : Blocks d →⋆ₐ[ℂ] Blocks (d+1) where
  toFun := nextBlock
  map_one' := next_one d
  map_zero' := by simpa using next_smul 0 (1 : Blocks d)
  map_add' a b := by
    funext n
    let e : Sector (d+1) n d ≃ Fin ((d+1).choose n) :=
      Fintype.equivFinOfCardEq (sector_dim (Nat.le_succ d) n)
    have he : restrictN (d+1) n (a+b) = restrictN (d+1) n a + restrictN (d+1) n b := by
      unfold restrictN
      rw [← blockDiagonal'_add]
      simp only [Pi.add_apply, add_kronecker]
      rfl
    exact (congrArg (reindexAlgEquiv ℂ ℂ e) he).trans (map_add _ _ _)
  map_mul' a b := by
    funext n
    let e : Sector (d+1) n d ≃ Fin ((d+1).choose n) :=
      Fintype.equivFinOfCardEq (sector_dim (Nat.le_succ d) n)
    exact (congrArg (reindexAlgEquiv ℂ ℂ e) (restrict_mul (d+1) n a b)).trans (map_mul _ _ _)
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, next_smul, next_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' a := by
    funext n
    simp only [nextBlock, restrict_star, Pi.star_apply, star_eq_conjTranspose,
      conjTranspose_reindex]

theorem pascal_injective (d : ℕ) : Function.Injective (pascal d) := by
  intro a b h
  apply sub_eq_zero.mp
  apply state_faithful (ν := 1/2) (by constructor <;> norm_num)
  rw [← consistency]
  change state _ (pascal d _) = 0
  rw [map_mul, map_star, map_sub, h, sub_self, mul_zero]
  simp [state]

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
theorem nested (ι : ∀ n, Blocks n →⋆ₐ[ℂ] R)
    (embed : ∀ n a, ι (n+1) (pascal n a) = ι n a) :
    Monotone (fun n => LinearMap.range (ι n).toLinearMap) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  obtain ⟨a,rfl⟩ := hx
  exact ⟨_,embed n a⟩
end
end EmergentSpaceTime
