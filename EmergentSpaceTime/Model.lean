import EmergentSpaceTime.Extremal
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
A concrete C*-algebra for the Pascal tower. Bounded sequences of blocks
form the C*-algebra `Seq`; the eventually coherent sequences form a star
subalgebra whose closure carries the limit of `state ν`. No quotient is
taken: the GNS construction removes the sequences that vanish eventually.
-/
namespace EmergentSpaceTime
open Matrix Finset Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator ENNReal
noncomputable section

/-- Nonempty blocks only: level `d` and particle number `j ≤ d`. -/
abbrev Idx := Σ d : ℕ, Fin (d+1)
abbrev Cell (i : Idx) := Matrix (Fin (i.1.choose i.2)) (Fin (i.1.choose i.2)) ℂ

instance (i : Idx) : Nonempty (Fin (i.1.choose i.2)) :=
  ⟨⟨0, Nat.choose_pos (Nat.le_of_lt_succ i.2.isLt)⟩⟩

instance (i : Idx) : NormOneClass (Cell i) := ⟨CStarRing.norm_one⟩

abbrev Seq := lp Cell ∞

instance : CStarAlgebra Seq where

theorem empty_block {d j : ℕ} (h : ¬ j ≤ d)
    (a b : Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ) : a = b := by
  ext i
  have hi := i.isLt
  have he := Nat.choose_eq_zero_of_lt (by omega : d < j)
  omega

/-- The level `d` of a sequence, as an element of `Blocks d`. -/
def row (d : ℕ) (x : Seq) : Blocks d := fun j =>
  if h : j ≤ d then x ⟨d, ⟨j, Nat.lt_succ_of_le h⟩⟩ else 0

theorem row_mul (d : ℕ) (x y : Seq) : row d (x*y) = row d x * row d y := by
  funext j
  by_cases h : j ≤ d
  · simp [row, h, lp.infty_coeFn_mul]
  · exact empty_block h _ _
theorem row_one (d : ℕ) : row d 1 = 1 := by
  funext j
  by_cases h : j ≤ d
  · simp [row, h, lp.infty_coeFn_one]
  · exact empty_block h _ _
theorem row_add (d : ℕ) (x y : Seq) : row d (x+y) = row d x + row d y := by
  funext j
  by_cases h : j ≤ d
  · simp [row, h]
  · exact empty_block h _ _
theorem row_sub (d : ℕ) (x y : Seq) : row d (x-y) = row d x - row d y := by
  funext j
  by_cases h : j ≤ d
  · simp [row, h]
  · exact empty_block h _ _
theorem row_smul (d : ℕ) (c : ℂ) (x : Seq) : row d (c • x) = c • row d x := by
  funext j
  by_cases h : j ≤ d
  · simp [row, h]
  · exact empty_block h _ _
theorem row_star (d : ℕ) (x : Seq) : row d (star x) = star (row d x) := by
  funext j
  by_cases h : j ≤ d
  · simp [row, h]
  · exact empty_block h _ _
theorem row_norm (d : ℕ) (x : Seq) (j : ℕ) : ‖row d x j‖ ≤ ‖x‖ := by
  by_cases h : j ≤ d
  · simp only [row, h, dite_true]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero x _
  · rw [empty_block h (row d x j) 0, norm_zero]
    exact norm_nonneg x

def castHom {k d : ℕ} (h : k = d) : Blocks k →⋆ₙₐ[ℂ] Blocks d :=
  h ▸ NonUnitalStarAlgHom.id ℂ (Blocks k)

/-- Iterated Pascal embedding from level `k`; zero below level `k`. -/
def lift (k : ℕ) : ∀ d, Blocks k →⋆ₙₐ[ℂ] Blocks d
  | 0 => if h : k = 0 then castHom h else 0
  | d+1 => if h : k = d+1 then castHom h else
      ((pascal d).toNonUnitalStarAlgHom).comp (lift k d)

theorem lift_self (k : ℕ) (a : Blocks k) : lift k k a = a := by
  cases k <;> simp [lift, castHom]

theorem lift_succ {k d : ℕ} (h : k ≤ d) (a : Blocks k) :
    lift k (d+1) a = pascal d (lift k d a) := by
  rw [lift, dif_neg (by omega)]
  rfl

theorem lift_lt {k d : ℕ} (h : d < k) (a : Blocks k) : lift k d a = 0 := by
  induction d with
  | zero => rw [lift, dif_neg (by omega)]; rfl
  | succ d ih =>
    rw [lift, dif_neg (by omega)]
    change pascal d (lift k d a) = 0
    rw [ih (by omega), map_zero]

theorem lift_one {k d : ℕ} (h : k ≤ d) : lift k d (1 : Blocks k) = 1 := by
  induction d, h using Nat.le_induction with
  | base => exact lift_self k 1
  | succ d h ih => rw [lift_succ h, ih, map_one]

theorem lift_state {k d : ℕ} (h : k ≤ d) (ν : ℝ) (a : Blocks k) :
    state ν (lift k d a) = state ν a := by
  induction d, h using Nat.le_induction with
  | base => rw [lift_self]
  | succ d h ih => rw [lift_succ h, ← ih]; exact consistency ν _

theorem lift_step {k d : ℕ} (h : k+1 ≤ d) (a : Blocks k) :
    lift (k+1) d (pascal k a) = lift k d a := by
  induction d, h using Nat.le_induction with
  | base => rw [lift_self, lift_succ le_rfl, lift_self]
  | succ d h ih => rw [lift_succ h, lift_succ (by omega), ih]

/-- A crude bound for the norm of the image of `a` under any star homomorphism. -/
def bnd {k : ℕ} (a : Blocks k) : ℝ := ∑ j ∈ range (k+1), ∑ i, ∑ l, ‖a j i l‖

theorem hom_bound {k d : ℕ} (φ : Blocks k →⋆ₙₐ[ℂ] Blocks d) (a : Blocks k) (j : ℕ) :
    ‖φ a j‖ ≤ bnd a := by
  have unit : ∀ (j0 : ℕ) (i l : Fin (k.choose j0)),
      ‖φ (Pi.single j0 (single i l (1 : ℂ))) j‖ ≤ 1 := by
    intro j0 i l
    let u : Blocks k := Pi.single j0 (single i l (1 : ℂ))
    let q : Blocks k := Pi.single j0 (single l l (1 : ℂ))
    have hu : star u * u = q := by
      change star (Pi.single j0 (single i l (1 : ℂ)) : Blocks k) *
        (Pi.single j0 (single i l (1 : ℂ)) : Blocks k) = _
      rw [← Pi.single_star, ← Pi.single_mul, star_eq_conjTranspose, conjTranspose_single,
        single_mul_single_same]
      simp [q]
    have hq : star q * q = q := by
      change star (Pi.single j0 (single l l (1 : ℂ)) : Blocks k) *
        (Pi.single j0 (single l l (1 : ℂ)) : Blocks k) = _
      rw [← Pi.single_star, ← Pi.single_mul, star_eq_conjTranspose, conjTranspose_single,
        single_mul_single_same]
      simp [q]
    have nq : ‖φ q j‖ ≤ 1 := by
      have e : star (φ q j) * φ q j = φ q j := by
        rw [← Pi.star_apply, ← map_star, ← Pi.mul_apply, ← map_mul, hq]
      have n := CStarRing.norm_star_mul_self (x := φ q j)
      rw [e] at n
      by_contra hc
      rw [not_le] at hc
      nlinarith [norm_nonneg (φ q j)]
    have e : star (φ u j) * φ u j = φ q j := by
      rw [← Pi.star_apply, ← map_star, ← Pi.mul_apply, ← map_mul, hu]
    have n := CStarRing.norm_star_mul_self (x := φ u j)
    rw [e] at n
    by_contra hc
    rw [not_le] at hc
    nlinarith [norm_nonneg (φ u j)]
  let ψ : Blocks k →ₗ[ℂ] Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ :=
    (LinearMap.proj j : Blocks d →ₗ[ℂ] _) ∘ₗ (φ : Blocks k →ₗ[ℂ] Blocks d)
  have cell : ∀ j0, Pi.single j0 (a j0) =
      ∑ i, ∑ l, a j0 i l • (Pi.single j0 (single i l (1 : ℂ)) : Blocks k) := by
    intro j0
    conv_lhs => rw [matrix_eq_sum_single (a j0)]
    change (LinearMap.single ℂ (fun j => Matrix (Fin (k.choose j)) (Fin (k.choose j)) ℂ) j0)
      _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_sum]
    apply sum_congr rfl
    intro l _
    have e : single i l (a j0 i l) = a j0 i l • single i l (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul]
    rfl
  have dec : φ a j = ∑ j0 ∈ range (k+1), ∑ i, ∑ l,
      a j0 i l • φ (Pi.single j0 (single i l (1 : ℂ))) j := by
    change ψ a = _
    conv_lhs => rw [blocks_decomp a]
    rw [map_sum]
    apply sum_congr rfl
    intro j0 _
    rw [cell, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_sum]
    apply sum_congr rfl
    intro l _
    rw [map_smul]
    rfl
  rw [dec]
  unfold bnd
  refine (norm_sum_le _ _).trans (sum_le_sum fun j0 _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (unit j0 i l)

theorem row_zero (d : ℕ) : row d 0 = 0 := by
  funext j
  by_cases h : j ≤ d
  · simp [row, h]
  · exact empty_block h _ _

/-- The sequence generated by an element of level `k`. -/
def seq (k : ℕ) (a : Blocks k) : Seq :=
  ⟨fun i => lift k i.1 a i.2, memℓp_infty_iff.mpr
    ⟨bnd a, by rintro _ ⟨i,rfl⟩; exact hom_bound _ a _⟩⟩

theorem row_seq (d k : ℕ) (a : Blocks k) : row d (seq k a) = lift k d a := by
  funext j
  by_cases h : j ≤ d
  · simp only [row, h, dite_true]
    rfl
  · exact empty_block h _ _

theorem diag_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ‖M i i‖ ≤ ‖M‖ := by
  let p : Matrix (Fin n) (Fin n) ℂ := single i i 1
  have hp : star p * p = p := by
    simp [p, star_eq_conjTranspose, conjTranspose_single]
  have hn : p ≠ 0 := by
    intro h
    have e := congrFun (congrFun h i) i
    simp [p] at e
  have np : ‖p‖ = 1 := by
    apply mul_left_cancel₀ (norm_pos_iff.mpr hn).ne'
    rw [← CStarRing.norm_star_mul_self, hp, mul_one]
  have hc : p * M * p = M i i • p := by
    simp [p, single_mul_mul_single, smul_single]
  calc
    _ = ‖p * M * p‖ := by rw [hc, norm_smul, np, mul_one]
    _ ≤ ‖p * M‖ * ‖p‖ := norm_mul_le _ _
    _ ≤ ‖M‖ := by simpa [np] using norm_mul_le p M

theorem state_le {d : ℕ} {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) (b : Blocks d) (c : ℝ)
    (hc : ∀ j, ‖b j‖ ≤ c) : ‖state ν b‖ ≤ c := by
  have mass : ∑ j ∈ range (d+1), prob ν d j * (d.choose j : ℝ) = 1 := by
    have h := state_one d ν
    simp only [state, Pi.one_apply, trace_one, Fintype.card_fin] at h
    unfold prob
    exact_mod_cast h
  calc
    _ ≤ ∑ j ∈ range (d+1), prob ν d j * (d.choose j : ℝ) * c := by
      apply le_trans (norm_sum_le _ _)
      apply sum_le_sum
      intro j _
      have hp : 0 ≤ prob ν d j :=
        mul_nonneg (pow_nonneg hν.1 _) (pow_nonneg (sub_nonneg.mpr hν.2) _)
      change ‖(prob ν d j : ℂ) * (b j).trace‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp
      have h := (norm_sum_le _ (fun i => b j i i)).trans
        (sum_le_sum (s := univ) fun i _ => (diag_le (b j) i).trans (hc j))
      simpa [Matrix.trace, diag_apply] using h
    _ = _ := by rw [← Finset.sum_mul, mass, one_mul]

/-- A free ultrafilter, used only to define the limit on all bounded sequences. -/
def U : Ultrafilter ℕ := Filter.hyperfilter ℕ

theorem U_le : (U : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Filter.hyperfilter_le_cofinite

section Limit
variable {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
include hν

theorem lim_exists (x : Seq) :
    ∃ z, Tendsto (fun d => state ν (row d x)) U (𝓝 z) := by
  have hb : ∀ d, state ν (row d x) ∈ Metric.closedBall (0 : ℂ) ‖x‖ := by
    intro d
    rw [mem_closedBall_zero_iff]
    exact state_le hν _ _ (row_norm d x)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds
    (U.map fun d => state ν (row d x))
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact univ_mem' hb)
  exact ⟨z,hz⟩

def lim (x : Seq) : ℂ := Classical.choose (lim_exists hν x)

theorem lim_spec (x : Seq) : Tendsto (fun d => state ν (row d x)) U (𝓝 (lim hν x)) :=
  Classical.choose_spec (lim_exists hν x)

theorem lim_eq {x : Seq} {z : ℂ} (h : Tendsto (fun d => state ν (row d x)) U (𝓝 z)) :
    lim hν x = z := tendsto_nhds_unique (lim_spec hν x) h

theorem lim_of_eventually {x : Seq} {c : ℂ} (k : ℕ)
    (h : ∀ d, k ≤ d → state ν (row d x) = c) : lim hν x = c := by
  apply lim_eq hν
  apply (tendsto_const_nhds (x := c)).congr'
  have e : ∀ᶠ d in atTop, c = state ν (row d x) :=
    (eventually_ge_atTop k).mono fun d hd => (h d hd).symm
  exact e.filter_mono U_le

def limL : Seq →ₗ[ℂ] ℂ where
  toFun := lim hν
  map_add' x y := lim_eq hν (((lim_spec hν x).add (lim_spec hν y)).congr fun d => by
    rw [row_add, state_add])
  map_smul' c x := lim_eq hν (((lim_spec hν x).const_mul c).congr fun d => by
    rw [row_smul, state_smul])

theorem lim_cyclic (x y : Seq) : lim hν (x*y) = lim hν (y*x) :=
  lim_eq hν ((lim_spec hν (y*x)).congr fun d => by rw [row_mul, row_mul, state_cyclic])

theorem lim_nonneg (x : Seq) : 0 ≤ lim hν (star x * x) :=
  ge_of_tendsto' (lim_spec hν (star x * x)) fun d => by
    rw [row_mul, row_star]
    exact state_positive hν _
end Limit

/-- Eventually coherent sequences. -/
def coh : StarSubalgebra ℂ Seq where
  carrier := {x | ∃ k, ∀ d, k ≤ d → row (d+1) x = pascal d (row d x)}
  zero_mem' := ⟨0, fun d _ => by rw [row_zero, row_zero, map_zero]⟩
  one_mem' := ⟨0, fun d _ => by rw [row_one, row_one, map_one]⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨max k l, fun d hd => by
      rw [row_add, row_add, hk d (le_trans (le_max_left _ _) hd),
        hl d (le_trans (le_max_right _ _) hd), map_add]⟩
  mul_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    exact ⟨max k l, fun d hd => by
      rw [row_mul, row_mul, hk d (le_trans (le_max_left _ _) hd),
        hl d (le_trans (le_max_right _ _) hd), map_mul]⟩
  algebraMap_mem' c := ⟨0, fun d _ => by
    rw [Algebra.algebraMap_eq_smul_one, row_smul, row_smul, row_one, row_one, map_smul, map_one]⟩
  star_mem' := by
    rintro x ⟨k,hk⟩
    exact ⟨k, fun d hd => by rw [row_star, row_star, hk d hd, map_star]⟩

theorem seq_mem (k : ℕ) (a : Blocks k) : seq k a ∈ coh :=
  ⟨k, fun d hd => by rw [row_seq, row_seq, lift_succ hd]⟩

/-- The C*-algebra of the model: the closure of the coherent sequences. -/
abbrev Lim : StarSubalgebra ℂ Seq := coh.topologicalClosure

instance : IsClosed (Lim : Set Seq) := coh.isClosed_topologicalClosure
example : CStarAlgebra Lim := inferInstance

theorem lim_closure : (Lim : Set Seq) = closure (coh : Set Seq) :=
  StarSubalgebra.topologicalClosure_coe _
end
end EmergentSpaceTime
