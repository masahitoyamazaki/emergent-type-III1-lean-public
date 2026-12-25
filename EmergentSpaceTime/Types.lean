import EmergentSpaceTime.Crossed

namespace EmergentSpaceTime
open Filter Topology
noncomputable section

/- Projection-theoretic criteria for von Neumann factors.
Topologies used for AF approximation below must be the weak operator topology. -/
variable {B : Type*} [Ring B] [StarRing B]
def Proj (p : B) := star p = p ∧ p*p = p
def FinProj (p : B) := Proj p ∧ ∀ v : B, star v*v = p → (v*star v)*p = v*star v →
  v*star v = p
def Atom (p : B) := Proj p ∧ p ≠ 0 ∧ ∀ q : B, Proj q → q*p = q → q ≠ 0 → q = p
def IIone (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] :=
  Factor A ∧ FinProj (1 : A) ∧ ¬ Module.Finite ℂ A
def IIinf (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] :=
  Factor A ∧ ¬ FinProj (1 : A) ∧ (∃ p : A, p ≠ 0 ∧ FinProj p) ∧ ¬ ∃ p : A, Atom p

def Hyperfinite (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [TopologicalSpace A] :=
  T2Space A ∧ IsTopologicalAddGroup A ∧ ContinuousSMul ℂ A ∧
  ∃ M : ℕ → Submodule ℂ A, Monotone M ∧ (∀ n, Module.Finite ℂ (M n)) ∧
    (∀ n, (1 : A) ∈ M n) ∧ (∀ n, ∀ x ∈ M n, star x ∈ M n) ∧
    (∀ n, ∀ x ∈ M n, ∀ y ∈ M n, x*y ∈ M n) ∧ Dense (⋃ n, (M n : Set A))

theorem finite_blocks (d : ℕ) : Module.Finite ℂ (Blocks d) := by
  let f : Blocks d →ₗ[ℂ] (∀ j : Fin (d+1), Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ) :=
    { toFun := fun x j => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro a b h
  funext j
  by_cases hj : j ≤ d
  · exact congrFun h ⟨j,by omega⟩
  · ext i
    have hi := i.isLt
    have he := Nat.choose_eq_zero_of_lt (by omega : d < j)
    omega

variable {R H I K N : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [Ring N] [StarRing N] [Algebra ℂ N]
  {g : GNS R H} {F : FreeFlow g} {ν : ℝ} {S : SpectralTheory F.α}
  {P : Crossed S N}

theorem GNS.finiteUnit (g : GNS R H) : FinProj (1 : R) := by
  refine ⟨⟨star_one _,one_mul _⟩,?_⟩
  intro v hv _
  have ht : g.τ (v*star v) = 1 := by rw [g.cyclic,hv,g.normed]
  have h : g.τ (star (v*star v)*(v*star v)) = star (g.τ (v*star v))*g.τ (v*star v) := by
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (star v), hv, one_mul, ht, star_one,one_mul]
  rw [g.variance_zero _ h, ht, map_one]

theorem LocalCAR.typeIIone (L : LocalCAR F ν) : IIone R :=
  ⟨L.factor, g.finiteUnit, L.infinite⟩

theorem hyperfinite_of_blocks [TopologicalSpace R] [T2Space R] [IsTopologicalAddGroup R]
    [ContinuousSMul ℂ R] (ι : ∀ d, Blocks d →⋆ₐ[ℂ] R)
    (inc : Monotone (fun d => LinearMap.range (ι d).toLinearMap))
    (dense : Dense (⋃ d, Set.range (ι d))) : Hyperfinite R := by
  refine ⟨inferInstance, inferInstance, inferInstance, _,inc,?_,?_,?_,?_,dense⟩
  · intro d
    letI := finite_blocks d
    apply Module.Finite.of_surjective (ι d).toLinearMap.rangeRestrict
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  · intro d; exact ⟨1,map_one (ι d)⟩
  · rintro d _ ⟨x,rfl⟩; exact ⟨star x,map_star (ι d) x⟩
  · rintro d _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact ⟨x*y,map_mul (ι d) x y⟩

theorem LocalCAR.hyperfinite [TopologicalSpace R] [T2Space R] [IsTopologicalAddGroup R]
    [ContinuousSMul ℂ R] (L : LocalCAR F ν)
    (inc : Monotone (fun d => LinearMap.range (L.ι d).toLinearMap))
    (dense : Dense (⋃ d, Set.range (L.ι d))) : Hyperfinite R :=
  hyperfinite_of_blocks L.ι inc dense

end
end EmergentSpaceTime
