import EmergentSpaceTime.Main
import EmergentSpaceTime.Pascal
import EmergentSpaceTime.Frequencies

namespace EmergentSpaceTime
open Filter Topology
noncomputable section

variable {R H E I K N M C L : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [Ring N] [StarRing N] [Algebra ℂ N]
  [Ring M] [StarRing M] [Algebra ℂ M]
  [Ring C] [StarRing C] [Algebra ℂ C]
  [Ring L] [StarRing L] [Algebra ℂ L]
  [Nontrivial R] [TopologicalSpace R] [T2Space R] [IsTopologicalAddGroup R] [ContinuousSMul ℂ R]
  [TopologicalSpace N] [TopologicalSpace M]
  {α : ℝ → R → R} {words : Set R} {ν : ℝ} {g : GNS R H}

/-- The results on the time evolution and the first crossed product
(Sections 3 and 4 of the paper). The one-particle Hamiltonian enters only
through absolute continuity (`AC`) and the density of the differences of
its energies (`DenseDifferences`). No scale invariance is assumed. -/
theorem time_evolution (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (ι : ∀ d, Blocks d →⋆ₐ[ℂ] R)
    (embed : ∀ d a, ι (d+1) (pascal d a) = ι d a)
    (trace : ∀ d a, g.τ (ι d a) = state ν a)
    (dense : Dense (⋃ d, Set.range (ι d)))
    (m : Modes E α words) (q : QuasiFree g m ν) (ac : AC m.time)
    (differences : DenseDifferences m.time)
    (d : Dynamics g α words)
    (S : SpectralTheory α) (sub : SpectralSubspaces m S)
    (P : Crossed (F := d.flow q ac) S N)
    (T : DualTrace P) (trT : TraceTheory T) (X : DualCrossed P L)
    (amenable₁ : Hyperfinite R → Hyperfinite N)
    (n : ℕ → ℕ) (hn : ∀ j, n j ≤ j)
    (limit : Tendsto (fun j => (n j : ℝ) / j) atTop (𝓝 ν)) :
    (∀ k (a : Blocks k), Tendsto
      (fun j => (restrictN j (n j) a).trace / (j.choose (n j) : ℂ))
      atTop (𝓝 (g.τ (ι k a)))) ∧
    (IIone R ∧ Hyperfinite R) ∧
    (∀ x y, Tendsto (fun t => g.τ (star x * α t y)) (cocompact ℝ)
      (𝓝 (star (g.τ x) * g.τ y))) ∧
    (∀ x, (∀ t, α t x = x) → x = algebraMap ℂ R (g.τ x)) ∧
    (∀ t : ℝ, t ≠ 0 → ¬ ∃ v : Rˣ, ∀ x, α t x = (v : R) * x * (↑(v⁻¹) : R)) ∧
    S.sp α = Set.univ ∧ S.connes = Set.univ ∧
    (IIinf N ∧ Hyperfinite N) ∧ T.τ 1 = ⊤ :=
  first_stage (d.localCAR q ac hν ι trace) (nested ι embed) dense
    (sub.full q hν differences) trT X amenable₁ n hn limit

/-- Main conditional theorem. In addition to the hypotheses of
`time_evolution`, the Hamiltonian is scale-free up to an additive
constant, and `lift` implements its dilations. The hypotheses specify the
tracial GNS representation of the Pascal system, finite CAR and the
quasi-free Wick theorem, the spectral theorem, and the crossed-product
theory. All references to the two actions and the two crossed products
use the same representation and the same spectral dilations. -/
theorem paper (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (ι : ∀ d, Blocks d →⋆ₐ[ℂ] R)
    (embed : ∀ d a, ι (d+1) (pascal d a) = ι d a)
    (trace : ∀ d a, g.τ (ι d a) = state ν a)
    (dense : Dense (⋃ d, Set.range (ι d)))
    (m : Modes E α words) (q : QuasiFree g m ν) (ac : AC m.time)
    (scaleFree : ScaleFree m.time)
    (d : Dynamics g α words)
    (S : SpectralTheory α) (sub : SpectralSubspaces m S)
    (P : Crossed (F := d.flow q ac) S N)
    (T : DualTrace P) (trT : TraceTheory T) (X : DualCrossed P L)
    (amenable₁ : Hyperfinite R → Hyperfinite N)
    (lift : Lift I K (d.flow q ac)) (ext : Extension P)
    (A : Core M C) (B : Second T ext lift A) (dual : Duality B)
    (amenable₂ : Hyperfinite N → Hyperfinite M)
    (n : ℕ → ℕ) (hn : ∀ j, n j ≤ j)
    (limit : Tendsto (fun j => (n j : ℝ) / j) atTop (𝓝 ν)) :
    (∀ k (a : Blocks k), Tendsto
      (fun j => (restrictN j (n j) a).trace / (j.choose (n j) : ℂ))
      atTop (𝓝 (g.τ (ι k a)))) ∧
    (IIone R ∧ Hyperfinite R) ∧
    (∀ x y, Tendsto (fun t => g.τ (star x * α t y)) (cocompact ℝ)
      (𝓝 (star (g.τ x) * g.τ y))) ∧
    (∀ x, (∀ t, α t x = x) → x = algebraMap ℂ R (g.τ x)) ∧
    (∀ t : ℝ, t ≠ 0 → ¬ ∃ v : Rˣ, ∀ x, α t x = (v : R) * x * (↑(v⁻¹) : R)) ∧
    S.sp α = Set.univ ∧ S.connes = Set.univ ∧
    (IIinf N ∧ Hyperfinite N) ∧ T.τ 1 = ⊤ ∧
    (∀ s t x, lift.scale s (α t x) = α (Real.exp (2*s)*t) (lift.scale s x)) ∧
    (ext.θ lift 0 = 1 ∧ ∀ s t, ext.θ lift (s+t) = ext.θ lift s * ext.θ lift t) ∧
    (∀ s x, Positive x → T.τ (ext.θ lift s x) = ENNReal.ofReal (Real.exp (-2*s)) * T.τ x) ∧
    (∀ r, A.σ r = B.dual (-2*r)) ∧
    (IIIone A ∧ Hyperfinite M) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := time_evolution hν ι embed trace dense m q ac
    scaleFree.differences d S sub P T trT X amenable₁ n hn limit
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9, second_stage h8.1.1 h8.2 B dual amenable₂⟩

end
end EmergentSpaceTime
