import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Star.Subalgebra

/-!
Von Neumann's density theorem in the form needed here: a unital star
subalgebra of bounded operators approximates every element of its double
commutant on finitely many vectors.
-/
namespace EmergentSpaceTime
noncomputable section
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Amplification
variable (n : ℕ)
abbrev Amp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) :=
  PiLp 2 (fun _ : Fin n => H)

def ampEquiv : Amp H n ≃L[ℂ] (Fin n → H) := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)

/-- Diagonal amplification of an operator. -/
def dg (a : H →L[ℂ] H) : Amp H n →L[ℂ] Amp H n :=
  (ampEquiv n).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => a ∘L ContinuousLinearMap.proj i) ∘L
      (ampEquiv n).toContinuousLinearMap
def inj (j : Fin n) : H →L[ℂ] Amp H n :=
  (ampEquiv n).symm.toContinuousLinearMap ∘L ContinuousLinearMap.single ℂ (fun _ => H) j
def prj (i : Fin n) : Amp H n →L[ℂ] H :=
  ContinuousLinearMap.proj i ∘L (ampEquiv n).toContinuousLinearMap

theorem dg_apply (a : H →L[ℂ] H) (w : Amp H n) (i : Fin n) : dg n a w i = a (w i) := rfl
theorem prj_apply (w : Amp H n) (i : Fin n) : prj n i w = w i := rfl
theorem inj_apply (j : Fin n) (h : H) (i : Fin n) :
    inj n j h i = if i = j then h else 0 := by
  change (Pi.single j h : Fin n → H) i = _
  rw [Pi.single_apply]

theorem expand (w : Amp H n) : w = ∑ j, inj n j (w j) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [inj_apply]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
end Amplification

variable [CompleteSpace H]

theorem vn_density (M : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H →L[ℂ] H)
    (hx : ∀ y : H →L[ℂ] H, (∀ m ∈ M, y * m = m * y) → x * y = y * x)
    (n : ℕ) (v : Fin n → H) (ε : ℝ) (hε : 0 < ε) :
    ∃ m ∈ M, ∀ i, ‖x (v i) - m (v i)‖ < ε := by
  let ξ0 : Amp H n := (ampEquiv n).symm v
  let L : M →ₗ[ℂ] Amp H n :=
    { toFun := fun m => dg n m.val ξ0
      map_add' := fun a b => by ext i; rfl
      map_smul' := fun c a => by ext i; rfl }
  let V := (LinearMap.range L).topologicalClosure
  have closed : IsClosed (V : Set (Amp H n)) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace V := closed.completeSpace_coe
  let T := V.starProjection
  have inv : ∀ m ∈ M, ∀ w ∈ V, dg n m w ∈ V := by
    intro m hm w hw
    refine map_mem_closure (dg n m).continuous hw ?_
    rintro _ ⟨m', rfl⟩
    exact ⟨(⟨m,hm⟩ : M) * m', rfl⟩
  have adj : ∀ (a : H →L[ℂ] H) (u w : Amp H n),
      ⟪dg n a u, w⟫_ℂ = ⟪u, dg n (star a) w⟫_ℂ := by
    intro a u w
    simp only [PiLp.inner_apply, dg_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have invo : ∀ m ∈ M, ∀ w ∈ Vᗮ, dg n m w ∈ Vᗮ := by
    intro m hm w hw u hu
    have e := adj (star m) u w
    rw [star_star] at e
    rw [← e]
    exact hw _ (inv _ (star_mem hm) u hu)
  have comm : ∀ m ∈ M, ∀ w, T (dg n m w) = dg n m (T w) := by
    intro m hm w
    apply Submodule.eq_starProjection_of_mem_orthogonal
      (inv m hm _ (Submodule.starProjection_apply_mem V w))
    rw [← map_sub]
    exact invo m hm _ (V.sub_starProjection_mem_orthogonal w)
  have ent : ∀ i j, x * (prj n i ∘L T ∘L inj n j) = (prj n i ∘L T ∘L inj n j) * x := by
    intro i j
    apply hx
    intro m hm
    ext h
    change prj n i (T (inj n j (m h))) = m (prj n i (T (inj n j h)))
    have e : inj n j (m h) = dg n m (inj n j h) := by
      ext k
      rw [dg_apply, inj_apply, inj_apply]
      split_ifs
      · rfl
      · rw [map_zero]
    rw [e, comm m hm]
    rfl
  have commx : ∀ w, T (dg n x w) = dg n x (T w) := by
    intro w
    have e1 : dg n x w = ∑ j, inj n j (x (w j)) := by
      conv_lhs => rw [expand n (dg n x w)]
      rfl
    have e2 : T w = ∑ j, T (inj n j (w j)) := by
      conv_lhs => rw [expand n w]
      rw [map_sum]
    ext i
    change prj n i (T (dg n x w)) = x (prj n i (T w))
    rw [e1, e2, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (congrArg (fun E : H →L[ℂ] H => E (w j)) (ent i j)).symm
  have mem0 : ξ0 ∈ V := subset_closure ⟨1, by ext i; rfl⟩
  have memx : dg n x ξ0 ∈ V := by
    rw [← Submodule.starProjection_eq_self_iff]
    change T (dg n x ξ0) = _
    rw [commx]
    exact congrArg (dg n x) (Submodule.starProjection_eq_self_iff.mpr mem0)
  obtain ⟨_, ⟨m, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp memx ε hε
  refine ⟨m.val, m.property, fun i => lt_of_le_of_lt ?_ hd⟩
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (dg n x ξ0 - L m) i

end
end EmergentSpaceTime
