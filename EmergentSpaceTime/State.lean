import EmergentSpaceTime.Finite
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace EmergentSpaceTime
open Matrix Finset
open scoped ComplexOrder
noncomputable section

def prob (ν : ℝ) (d j : ℕ) : ℝ := ν^j * (1-ν)^(d-j)
def density {d : ℕ} (ν : ℝ) : Blocks d := fun j => (prob ν d j : ℂ) • 1

theorem density_formula {d : ℕ} (ν : ℝ) (A : Blocks d) :
    state ν A = ∑ j ∈ range (d+1), ((density (d := d) ν * A) j).trace := by
  simp only [state, density, prob, Pi.mul_apply, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul]

theorem state_add {d : ℕ} (ν : ℝ) (A B : Blocks d) :
    state ν (A+B) = state ν A + state ν B := by
  simp [state, mul_add, sum_add_distrib]
theorem state_smul {d : ℕ} (ν : ℝ) (c : ℂ) (A : Blocks d) :
    state ν (c • A) = c * state ν A := by
  simp only [state, Pi.smul_apply, trace_smul, smul_eq_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem state_positive {d : ℕ} {ν : ℝ} (h : ν ∈ Set.Icc (0 : ℝ) 1) (A : Blocks d) :
    0 ≤ state ν (star A * A) := by
  apply sum_nonneg
  intro j _
  apply mul_nonneg _ (posSemidef_conjTranspose_mul_self (A j)).trace_nonneg
  exact_mod_cast mul_nonneg (pow_nonneg h.1 j) (pow_nonneg (sub_nonneg.mpr h.2) (d-j))

theorem state_invariant {d : ℕ} (ν : ℝ) (A : Blocks d) (u : (Blocks d)ˣ) :
    state ν ((u : Blocks d)*A*(↑(u⁻¹) : Blocks d)) = state ν A := by
  rw [state_cyclic, ← mul_assoc, Units.inv_mul, one_mul]

theorem gibbs {ν : ℝ} (h : ν ∈ Set.Ioo (0 : ℝ) 1) {j d : ℕ} (hj : j ≤ d) :
    let β := -Real.log (ν / (1-ν))
    prob ν d j = Real.exp (-β*j) / (1+Real.exp (-β))^d := by
  dsimp
  have hp := sub_pos.mpr h.2
  have hν := h.1
  rw [neg_neg, mul_comm _ (j : ℝ), Real.exp_nat_mul, Real.exp_log (div_pos hν hp)]
  rw [show 1+ν/(1-ν) = (1-ν)⁻¹ by field_simp; ring, inv_pow, div_inv_eq_mul, div_pow]
  unfold prob
  rw [show (1-ν)^d = (1-ν)^j * (1-ν)^(d-j) by rw [← pow_add, Nat.add_sub_of_le hj]]
  field_simp

/-- Adding one level is the Pascal embedding, in the occupation basis.
The trace does not depend on the choice of basis enumeration. -/
def nextBlock {d : ℕ} (A : Blocks d) : Blocks (d+1) := fun n =>
  let e : Sector (d+1) n d ≃ Fin ((d+1).choose n) :=
    Fintype.equivFinOfCardEq (sector_dim (Nat.le_succ d) n)
  reindex e e (restrictN (d+1) n A)

theorem next_trace {d : ℕ} (A : Blocks d) (n : ℕ) :
    (nextBlock A n).trace =
      ∑ j ∈ range (d+1), (A j).trace * (mult (d+1) n d j : ℂ) := by
  let e : Sector (d+1) n d ≃ Fin ((d+1).choose n) :=
    Fintype.equivFinOfCardEq (sector_dim (Nat.le_succ d) n)
  have h : (nextBlock A n).trace = (restrictN (d+1) n A).trace := by
    exact e.symm.sum_comp (fun i => restrictN (d+1) n A i i)
  rw [h, restrictN, trace_blockDiagonal', ← Fin.sum_univ_eq_sum_range
    (fun j => (A j).trace * (mult (d+1) n d j : ℂ))]
  simp only [trace_kronecker, trace_one, Fintype.card_fin]

theorem consistency {d : ℕ} (ν : ℝ) (A : Blocks d) :
    state ν (nextBlock A) = state ν A := by
  unfold state
  simp_rw [next_trace, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  let f := fun n => ((ν^n * (1-ν)^(d+1-n) : ℝ) : ℂ) *
    ((A j).trace * (mult (d+1) n d j : ℂ))
  have hs : ({j,j+1} : Finset ℕ) ⊆ range (d+1+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    apply mem_range.mpr; omega
  have hsum : ∑ n ∈ ({j,j+1} : Finset ℕ), f n = ∑ n ∈ range (d+1+1), f n := by
    apply sum_subset hs
    intro i _ hi
    simp only [mem_insert,mem_singleton] at hi
    have z : mult (d+1) i d j = 0 := by
      unfold mult
      split
      · exact Nat.choose_eq_zero_of_lt (by omega)
      · rfl
    simp [f,z]
  rw [← hsum,sum_pair (by omega : j ≠ j+1)]
  simp only [f,mult,if_pos (le_refl j),if_pos (Nat.le_succ j),Nat.add_sub_cancel_left,
    Nat.sub_self,Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one,mul_one,
    show d+1-j = d-j+1 by omega, show d+1-(j+1) = d-j by omega, pow_succ]
  push_cast
  ring
end
end EmergentSpaceTime
