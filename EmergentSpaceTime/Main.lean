import EmergentSpaceTime.Duality

namespace EmergentSpaceTime
open Topology Filter
noncomputable section

variable {R H I K N M C : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [Ring N] [StarRing N] [Algebra ℂ N]
  [Ring M] [StarRing M] [Algebra ℂ M]
  [Ring C] [StarRing C] [Algebra ℂ C]

/-- Continuous core interface. The action σ must be the modular group
of a faithful normal semifinite weight. -/
structure Core (M C : Type*) [Ring M] [StarRing M] [Algebra ℂ M]
    [Ring C] [StarRing C] [Algebra ℂ C] where
  σ : ℝ → M ≃⋆ₐ[ℂ] M
  ι : M →⋆ₐ[ℂ] C
  inj : Function.Injective ι
  u : ℝ → Cˣ
  u_unitary : ∀ t, star (u t : C) = ↑((u t)⁻¹)
  u_zero : u 0 = 1
  u_add : ∀ s t, u (s + t) = u s * u t
  cov : ∀ t x, ι (σ t x) * (u t : C) = (u t : C) * ι x
  modular : ∀ z, (∀ b, z*b = b*z) → ∀ t, σ t z = z
  gen : ∀ w : C, (∀ x, w * ι x = ι x * w) → (∀ t, w * (u t : C) = (u t : C) * w) →
      ∀ b, w*b = b*w
  dual : ℝ → C ≃⋆ₐ[ℂ] C
  dual_fixed : ∀ w : C, (∀ s, dual s w = w) ↔ ∃ x, ι x = w
  dual_char : ∀ s t : ℝ, dual s (u t : C) = Complex.exp ((s * t : ℝ) * Complex.I) • (u t : C)

/-- Connes–Takesaki criterion for type III₁: the continuous core is a factor.
The explicit exclusion of nonzero finite projections is also recorded. -/
def IIIone (_ : Core M C) :=
  Factor M ∧ (¬ ∃ p : M, p ≠ 0 ∧ FinProj p) ∧ Factor C

theorem Core.down (A : Core M C) (hf : Factor C) : Factor M := by
  refine ⟨⟨0, 1, fun h => ?_⟩, ?_⟩
  · haveI : Nontrivial C := hf.1
    exact zero_ne_one (by rw [← map_zero A.ι, ← map_one A.ι, h])
  · apply center_of_core (algebraMap ℂ M) A.ι.toRingHom A.inj (fun t => A.σ t) (fun t => (A.u t : C))
      A.cov A.modular A.gen
    intro w hw
    obtain ⟨c,hc⟩ := hf.2 w hw
    exact ⟨c, hc.trans (A.ι.commutes c).symm⟩

variable {g : GNS R H} {F : FreeFlow g} {ν : ℝ} {S : SpectralTheory F.α}
  {P : Crossed S N} {T : DualTrace P} {E : Extension P} {D : Lift I K F}

/-- The second crossed product and its dual weight. The two modular
formulas are the dual-weight theorem specialized to a trace. -/
structure Second (T : DualTrace P) (E : Extension P) (D : Lift I K F)
    (A : Core M C) where
  π : N →⋆ₐ[ℂ] M
  faithful : Function.Injective π
  u : ℝ → Mˣ
  u_unitary : ∀ s, star (u s : M) = ↑((u s)⁻¹)
  u_zero : u 0 = 1
  u_add : ∀ s t, u (s + t) = u s * u t
  cov : ∀ s x, π (E.θ D s x) * ↑(u s) = ↑(u s) * π x
  dual : ℝ → M ≃⋆ₐ[ℂ] M
  fixed : ∀ k x, dual k (π x) = π x
  character : ∀ k s, dual k ↑(u s) = Complex.exp ((k*s : ℝ)*Complex.I) • (↑(u s) : M)
  gen : ∀ a b : M ≃⋆ₐ[ℂ] M, (∀ x, a (π x) = b (π x)) →
    (∀ s, a ↑(u s) = b ↑(u s)) → a = b
  modularBase : ∀ r x, A.σ r (π x) = π x
  cocycle : ∀ s l : ℝ, (∀ x, Positive x → T.τ (E.θ D s x) =
    ENNReal.ofReal (Real.exp l) * T.τ x) →
    ∀ r : ℝ, A.σ r ↑(u s) = Complex.exp ((r*l : ℝ)*Complex.I) • (↑(u s) : M)

variable {A : Core M C}

/-- Two standard theorems. The first uses Takesaki duality and invariance
of the center under amplification, the second the core of a semifinite
factor (tensor product with the diffuse group algebra of ℝ). -/
structure Duality (B : Second T E D A) : Prop where
  takesaki : ∀ c : ℝ, c ≠ 0 → (∀ r, A.σ r = B.dual (c*r)) → Factor N → Factor C
  semifinite : Factor M → (∃ p : M, p ≠ 0 ∧ FinProj p) → ¬ Factor C

theorem Second.modular (B : Second T E D A) (hn : Factor N) (r : ℝ) :
    A.σ r = B.dual (-2*r) := by
  apply B.gen
  · intro x; rw [B.modularBase, B.fixed]
  · intro s
    rw [B.cocycle s (-2*s) (T.scaling E D hn s), B.character,
      show r*(-2*s) = -2*r*s by ring]

theorem typeIIIone (B : Second T E D A) (th : Duality B) (hn : Factor N) : IIIone A := by
  have hc := th.takesaki (-2) (by norm_num) (B.modular hn) hn
  have hm := A.down hc
  exact ⟨hm, fun hf => th.semifinite hm hf hc, hc⟩

/-- The time evolution and the first crossed product. The only spectral
input is `Sp(α) = ℝ`; neither a dilation nor a scaling flow is assumed.
The ambient topologies on R and N are weak operator topologies. -/
theorem first_stage {L : Type*} [Ring L] [StarRing L] [Algebra ℂ L]
    [Nontrivial R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalAddGroup R] [ContinuousSMul ℂ R] [TopologicalSpace N]
    (Λ : LocalCAR F ν)
    (inc : Monotone (fun d => LinearMap.range (Λ.ι d).toLinearMap))
    (dense : Dense (⋃ d, Set.range (Λ.ι d)))
    (full : S.sp F.α = Set.univ)
    (Q : TraceTheory T) (X : DualCrossed P L)
    (amenable₁ : Hyperfinite R → Hyperfinite N)
    (n : ℕ → ℕ) (hn : ∀ m, n m ≤ m)
    (limit : Tendsto (fun m => (n m : ℝ) / m) atTop (𝓝 ν)) :
    (∀ d (a : Blocks d), Tendsto
      (fun m => (restrictN m (n m) a).trace / (m.choose (n m) : ℂ))
      atTop (𝓝 (g.τ (Λ.ι d a)))) ∧
    (IIone R ∧ Hyperfinite R) ∧
    (∀ x y, Tendsto (fun t => g.τ (star x * F.α t y)) (cocompact ℝ)
      (𝓝 (star (g.τ x) * g.τ y))) ∧
    (∀ x, (∀ t, F.α t x = x) → x = algebraMap ℂ R (g.τ x)) ∧
    (∀ t : ℝ, t ≠ 0 → ¬ ∃ v : Rˣ, ∀ x, F.α t x = (v : R) * x * (↑(v⁻¹) : R)) ∧
    S.sp F.α = Set.univ ∧ S.connes = Set.univ ∧
    (IIinf N ∧ Hyperfinite N) ∧ T.τ 1 = ⊤ := by
  have hr := Λ.hyperfinite inc dense
  exact ⟨fun d a => Λ.local_limit d a n hn limit, ⟨Λ.typeIIone,hr⟩, F.mix, F.fixed,
    fun _ ht => Λ.outer ht, full, S.gamma full,
    ⟨typeIIinf_of_duality Q X Λ.factor (first_factor P full), amenable₁ hr⟩, Q.unit⟩

/-- The trace-scaling flow and the second crossed product. The dilation
`D` enters only here. The ambient topologies are weak operator topologies. -/
theorem second_stage [TopologicalSpace N] [TopologicalSpace M]
    (hn : Factor N) (hyper : Hyperfinite N)
    (B : Second T E D A) (th : Duality B)
    (amenable₂ : Hyperfinite N → Hyperfinite M) :
    (∀ s t x, D.scale s (F.α t x) = F.α (Real.exp (2*s)*t) (D.scale s x)) ∧
    (E.θ D 0 = 1 ∧ ∀ s t, E.θ D (s+t) = E.θ D s * E.θ D t) ∧
    (∀ s x, Positive x → T.τ (E.θ D s x) = ENNReal.ofReal (Real.exp (-2*s)) * T.τ x) ∧
    (∀ r, A.σ r = B.dual (-2*r)) ∧
    (IIIone A ∧ Hyperfinite M) :=
  ⟨D.covariance, ⟨E.zero D,E.add D⟩, T.scaling E D hn, B.modular hn,
    ⟨typeIIIone B th hn,amenable₂ hyper⟩⟩
end
end EmergentSpaceTime
