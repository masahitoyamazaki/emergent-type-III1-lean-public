import EmergentSpaceTime.Representation
import EmergentSpaceTime.GNS
import EmergentSpaceTime.VNDensity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
The vacuum functional on the double commutant of a GNS representation.
The image of the C*-algebra is dense in the weak operator topology by
von Neumann's density theorem, so a tracial state gives tracial GNS data
on the von Neumann algebra.
-/
namespace EmergentSpaceTime.Representation
noncomputable section
open Topology
open scoped InnerProductSpace ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (φ : A →ₚ[ℂ] ℂ)

def vec : Operators φ →ₗ[ℂ] φ.GNS where
  toFun x := x.val (Ω φ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def τ (x : Operators φ) := ⟪Ω φ, vec φ x⟫_ℂ

theorem ip (x y : Operators φ) : ⟪vec φ x, vec φ y⟫_ℂ = τ φ (star x * y) := by
  exact (ContinuousLinearMap.adjoint_inner_right x.val (Ω φ) (vec φ y)).symm

theorem law (a : A) : τ φ (π φ a) = φ a := vacuum φ a

theorem tau_one (h : φ 1 = 1) : τ φ 1 = 1 := by
  rw [← map_one (π φ)]
  exact (vacuum φ 1).trans h

/-- Matrix coefficients define WOT on the concrete bicommutant.
This is kept separate from the operator norm topology. -/
def wot : TopologicalSpace (Operators φ) :=
  TopologicalSpace.induced
    (fun x : Operators φ => fun p : φ.GNS × φ.GNS => ⟪p.2,x.val p.1⟫_ℂ) inferInstance

theorem finset_min {ι : Type*} (I : Finset ι) (g : ι → ℝ) (hg : ∀ a, 0 < g a) :
    ∃ ε > 0, ∀ a ∈ I, ε ≤ g a := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ε,hε,h⟩ := ih
    refine ⟨min ε (g a), lt_min hε (hg a), fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h b hb)

section Weak
local instance (priority := high) weakTopology : TopologicalSpace (Operators φ) := wot φ

theorem coefficient (v w : φ.GNS) :
    Continuous fun x : Operators φ => ⟪w,x.val v⟫_ℂ := by
  have h : Continuous (fun x : Operators φ => fun p : φ.GNS × φ.GNS => ⟪p.2,x.val p.1⟫_ℂ) :=
    continuous_induced_dom
  exact (continuous_apply (v,w)).comp h

theorem wot_t2 : T2Space (Operators φ) := by
  refine T2Space.of_injective_continuous (f := fun x : Operators φ =>
      fun p : φ.GNS × φ.GNS => ⟪p.2, x.val p.1⟫_ℂ) ?_ continuous_induced_dom
  intro x y h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply sub_eq_zero.mp
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right]
  have e := congrFun h (v, x.val v - y.val v)
  exact sub_eq_zero.mpr e

theorem wot_addGroup : IsTopologicalAddGroup (Operators φ) := by
  refine
    { continuous_add := ?_
      continuous_neg := ?_ }
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro p
    change Continuous fun q : Operators φ × Operators φ => ⟪p.2, (q.1 + q.2).val p.1⟫_ℂ
    have h : (fun q : Operators φ × Operators φ => ⟪p.2, (q.1 + q.2).val p.1⟫_ℂ) =
        fun q => ⟪p.2, q.1.val p.1⟫_ℂ + ⟪p.2, q.2.val p.1⟫_ℂ := by
      funext q
      change ⟪p.2, q.1.val p.1 + q.2.val p.1⟫_ℂ = _
      rw [inner_add_right]
    rw [h]
    exact ((coefficient φ p.1 p.2).comp continuous_fst).add
      ((coefficient φ p.1 p.2).comp continuous_snd)
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro p
    change Continuous fun x : Operators φ => ⟪p.2, (-x).val p.1⟫_ℂ
    have h : (fun x : Operators φ => ⟪p.2, (-x).val p.1⟫_ℂ) =
        fun x => -⟪p.2, x.val p.1⟫_ℂ := by
      funext x
      change ⟪p.2, -(x.val p.1)⟫_ℂ = _
      rw [inner_neg_right]
    rw [h]
    exact (coefficient φ p.1 p.2).neg

theorem wot_smul : ContinuousSMul ℂ (Operators φ) := by
  refine ⟨?_⟩
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro p
  change Continuous fun q : ℂ × Operators φ => ⟪p.2, (q.1 • q.2).val p.1⟫_ℂ
  have h : (fun q : ℂ × Operators φ => ⟪p.2, (q.1 • q.2).val p.1⟫_ℂ) =
      fun q => q.1 * ⟪p.2, q.2.val p.1⟫_ℂ := by
    funext q
    change ⟪p.2, q.1 • q.2.val p.1⟫_ℂ = _
    rw [inner_smul_right]
  rw [h]
  exact continuous_fst.mul ((coefficient φ p.1 p.2).comp continuous_snd)

theorem right_cont (y : Operators φ) : Continuous fun x => τ φ (x*y) :=
  coefficient φ (vec φ y) (Ω φ)

theorem left_cont (y : Operators φ) : Continuous fun x => τ φ (y*x) := by
  have h : (fun x => τ φ (y*x)) = fun x => ⟪vec φ (star y),vec φ x⟫_ℂ := by
    funext x
    rw [ip,star_star]
  rw [h]
  exact coefficient φ (Ω φ) (vec φ (star y))

theorem trace_of_dense {B : Type*} (f : B → Operators φ) (dense : DenseRange f)
    (tr : ∀ a b, τ φ (f a * f b) = τ φ (f b * f a)) (x y : Operators φ) :
    τ φ (x*y) = τ φ (y*x) := by
  refine dense.induction_on x (isClosed_eq (right_cont φ y) (left_cont φ y)) ?_
  intro a
  exact dense.induction_on y (isClosed_eq (left_cont φ (f a)) (right_cont φ (f a))) (tr a)

/-- The norm-continuous representation is continuous into WOT. -/
theorem pi_continuous : Continuous (π φ) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro p
  have c : Continuous fun a : A => φ.gnsStarAlgHom a :=
    AddMonoidHomClass.continuous_of_bound φ.gnsStarAlgHom 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le φ.gnsStarAlgHom a
  exact continuous_const.inner ((ContinuousLinearMap.apply ℂ φ.GNS p.1).continuous.comp c)

/-- Von Neumann's density theorem for the GNS representation. -/
theorem wot_dense : DenseRange (π φ) := by
  intro x
  refine closure_induced.mpr ?_
  rw [mem_closure_iff]
  intro o ho hxo
  obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp ho _ hxo
  have ex : ∀ a : φ.GNS × φ.GNS, ∃ δ > 0, a ∈ I →
      Metric.ball (⟪a.2,x.val a.1⟫_ℂ) δ ⊆ u a := by
    intro a
    by_cases h : a ∈ I
    · obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (hu a h).1 _ (hu a h).2
      exact ⟨δ,hδ,fun _ => hb⟩
    · exact ⟨1,one_pos,fun h' => absurd h' h⟩
  choose δ δpos δball using ex
  obtain ⟨ε,hε,hmin⟩ := finset_min I (fun a => δ a / (‖a.2‖+1))
    (fun a => div_pos (δpos a) (by positivity))
  have hx : ∀ y : φ.GNS →L[ℂ] φ.GNS, (∀ m ∈ φ.gnsStarAlgHom.range, y*m = m*y) →
      x.val * y = y * x.val := by
    intro y hy
    have hx' : x.val ∈ StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (Set.range φ.gnsStarAlgHom) :
          Set (φ.GNS →L[ℂ] φ.GNS)) := x.property
    refine ((StarSubalgebra.mem_centralizer_iff ℂ).mp hx' y ?_).1.symm
    refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro _ ⟨c,rfl⟩
    refine ⟨(hy _ ⟨c,rfl⟩).symm,?_⟩
    rw [← map_star]
    exact (hy _ ⟨star c,rfl⟩).symm
  let e := I.equivFin
  obtain ⟨m,⟨c,rfl⟩,hm⟩ := vn_density φ.gnsStarAlgHom.range x.val hx I.card
    (fun k => (e.symm k).val.1) ε hε
  refine ⟨_,hsub ?_,⟨π φ c,⟨c,rfl⟩,rfl⟩⟩
  intro a ha
  apply δball a ha
  rw [Metric.mem_ball, dist_eq_norm]
  have hk : ‖x.val a.1 - φ.gnsStarAlgHom c a.1‖ < ε := by
    simpa using hm (e ⟨a,ha⟩)
  have le := hmin a ha
  rw [le_div_iff₀ (by positivity)] at le
  have ineq : ‖⟪a.2,φ.gnsStarAlgHom c a.1⟫_ℂ - ⟪a.2,x.val a.1⟫_ℂ‖ ≤
      ‖a.2‖ * ‖x.val a.1 - φ.gnsStarAlgHom c a.1‖ := by
    rw [← inner_sub_right, norm_sub_rev (x.val a.1)]
    exact norm_inner_le_norm _ _
  have h1 := mul_le_mul_of_nonneg_left hk.le (norm_nonneg a.2)
  change ‖⟪a.2,φ.gnsStarAlgHom c a.1⟫_ℂ - ⟪a.2,x.val a.1⟫_ℂ‖ < δ a
  nlinarith [norm_nonneg a.2]

end Weak

theorem separating (tr : ∀ x y, τ φ (x*y) = τ φ (y*x)) : Function.Injective (vec φ) := by
  have zero (z : Operators φ) (hz : vec φ z = 0) : z = 0 := by
    have adj : vec φ (star z) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), ip, star_star, tr, ← ip, hz, inner_zero_left]
    have kill (a : Operators φ) : vec φ (z*a) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ),ip,star_mul,← mul_assoc,tr,← mul_assoc,← mul_assoc,tr]
      have h := ip φ (star z) (a*star a*star z)
      rw [star_star] at h
      rw [← h,adj,inner_zero_left]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change z.val x = 0
    refine (cyclic φ).induction_on x (isClosed_eq z.val.continuous continuous_const) ?_
    intro a
    exact kill (π φ a)
  intro a b h
  apply sub_eq_zero.mp
  exact zero _ (by rw [map_sub,h,sub_self])

/-- A tracial state on the C*-algebra is tracial on the double commutant. -/
theorem cyclic_trace (tr : ∀ a b : A, φ (a*b) = φ (b*a)) :
    ∀ x y, τ φ (x*y) = τ φ (y*x) := by
  apply trace_of_dense φ (π φ) (wot_dense φ)
  intro a c
  rw [← map_mul, ← map_mul, law, law, tr]

/-- Tracial GNS data on the von Neumann algebra of a tracial state. -/
def tracialGNS (unit : φ 1 = 1) (tr : ∀ a b : A, φ (a*b) = φ (b*a)) :
    GNS (Operators φ) φ.GNS where
  τ := τ φ
  J := vec φ
  inj := separating φ (cyclic_trace φ tr)
  normed := tau_one φ unit
  cyclic := cyclic_trace φ tr
  ip := ip φ
end
end EmergentSpaceTime.Representation
