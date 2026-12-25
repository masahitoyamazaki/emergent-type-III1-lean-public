import EmergentSpaceTime.Base
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.Complex.Basic

namespace EmergentSpaceTime
open Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder
noncomputable section

/-- Occupation basis. Blocks above d are zero-dimensional. -/
abbrev Blocks (d : ℕ) := ∀ j : ℕ, Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ
def mult (m n d j : ℕ) := if j ≤ n then (m-d).choose (n-j) else 0
abbrev Sector (m n d : ℕ) :=
  Σ j : Fin (d+1), Fin (d.choose j) × Fin (mult m n d j)

theorem sector_dim {m d : ℕ} (hd : d ≤ m) (n : ℕ) :
    Fintype.card (Sector m n d) = m.choose n := by
  simp only [Sector, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => d.choose j * mult m n d j)]
  have h := Nat.add_choose_eq d (m-d) n
  rw [Nat.add_sub_of_le hd, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => d.choose a * (m-d).choose b)] at h
  rw [h]
  by_cases hn : n ≤ d
  · rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hn)]
    have hz : ∑ j ∈ Ico (n+1) (d+1), d.choose j * mult m n d j = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' := (mem_Ico.mp hj).1
      simp [mult, show ¬ j ≤ n by omega]
    rw [hz, add_zero]
    apply sum_congr rfl
    intro j hj
    simp [mult, Nat.le_of_lt_succ (mem_range.mp hj)]
  · rw [← sum_range_add_sum_Ico (fun j => d.choose j * (m-d).choose (n-j))
      (Nat.succ_le_succ (le_of_not_ge hn))]
    have hz : ∑ j ∈ Ico (d+1) (n+1), d.choose j * (m-d).choose (n-j) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [Nat.choose_eq_zero_of_lt (show d < j from (mem_Ico.mp hj).1), zero_mul]
    rw [hz, add_zero]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp [mult, show j ≤ n by omega]

def restrictN {d : ℕ} (m n : ℕ) (A : Blocks d) :
    Matrix (Sector m n d) (Sector m n d) ℂ :=
  blockDiagonal' (fun j : Fin (d+1) =>
    A j ⊗ₖ (1 : Matrix (Fin (mult m n d j)) (Fin (mult m n d j)) ℂ))

def state {d : ℕ} (ν : ℝ) (A : Blocks d) : ℂ :=
  ∑ j ∈ range (d+1), ((ν^j*(1-ν)^(d-j) : ℝ) : ℂ) * (A j).trace

theorem trace_formula {d : ℕ} (m n : ℕ) (A : Blocks d) :
    (restrictN m n A).trace / (m.choose n : ℂ) =
      ∑ j ∈ range (d+1), (weight m n d j : ℂ) * (A j).trace := by
  unfold restrictN
  rw [trace_blockDiagonal', ← Fin.sum_univ_eq_sum_range
    (fun j => (weight m n d j : ℂ) * (A j).trace), div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [trace_kronecker, trace_one, Fintype.card_fin]
  by_cases hj : j.val ≤ n
  · simp [weight, mult, hj]; ring
  · simp [weight, mult, hj]

theorem sector_limit {d : ℕ} (A : Blocks d) (N : ℕ → ℕ) (hn : ∀ m, N m ≤ m)
    {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (h : Tendsto (fun m => (N m : ℝ) / m) atTop (𝓝 ν)) :
    Tendsto (fun m => (restrictN m (N m) A).trace / (m.choose (N m) : ℂ))
      atTop (𝓝 (state ν A)) := by
  simp_rw [trace_formula]
  exact trace_limit N hn hν h d (fun j => (A j).trace)

theorem state_one (d : ℕ) (ν : ℝ) : state ν (1 : Blocks d) = 1 := by
  simp only [state, Pi.one_apply, trace_one, Fintype.card_fin, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  rw [← add_pow, add_sub_cancel, one_pow]

theorem state_cyclic {d : ℕ} (ν : ℝ) (A B : Blocks d) :
    state ν (A*B) = state ν (B*A) := by
  unfold state
  exact sum_congr rfl fun j _ => congrArg (_ * ·) (trace_mul_comm (A j) (B j))

theorem state_faithful {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (A : Blocks d) (h : state ν (star A * A) = 0) : A = 0 := by
  have hp : ∀ j : ℕ, (0 : ℂ) < ((ν^j*(1-ν)^(d-j) : ℝ) : ℂ) := by
    intro j
    have h1 := hν.1
    have h2 := sub_pos.mpr hν.2
    exact_mod_cast (show (0 : ℝ) < ν^j*(1-ν)^(d-j) by positivity)
  unfold state at h
  have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j).le
    (posSemidef_conjTranspose_mul_self (A j)).trace_nonneg)).mp h
  funext j
  by_cases hj : j ≤ d
  · exact trace_conjTranspose_mul_self_eq_zero_iff.mp
      ((mul_eq_zero.mp (hz j (mem_range.mpr (by omega)))).resolve_left (hp j).ne')
  · ext i
    have hi := i.isLt
    have he := Nat.choose_eq_zero_of_lt (by omega : d < j)
    omega
end
end EmergentSpaceTime
