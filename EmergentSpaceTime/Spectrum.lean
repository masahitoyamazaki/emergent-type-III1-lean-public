import EmergentSpaceTime.GNS

namespace EmergentSpaceTime
open Filter Topology
noncomputable section
variable {R H : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Local CAR coordinates and the finite-dimensional second quantization
formula. The unitary is allowed to vary with the finite support. -/
structure LocalCAR {g : GNS R H} (F : FreeFlow g) (ν : ℝ) where
  density : ν ∈ Set.Ioo (0 : ℝ) 1
  ι : ∀ d, Blocks d →⋆ₐ[ℂ] R
  trace : ∀ d a, g.τ (ι d a) = state ν a
  finite_modes : ∀ t, ∀ y ∈ F.words, ∃ d : ℕ, ∃ ρ : Blocks d →⋆ₐ[ℂ] R, ∃ a : Blocks d, ∃ u : (Blocks d)ˣ,
    y = ρ a ∧ F.α t y = ρ ((u : Blocks d) * a * (↑(u⁻¹) : Blocks d))

def Factor (B : Type*) [Ring B] [Algebra ℂ B] : Prop :=
  Nontrivial B ∧ ∀ z : B, (∀ b, z*b = b*z) → ∃ c, z = algebraMap ℂ B c

namespace LocalCAR
variable {g : GNS R H} {F : FreeFlow g} {ν : ℝ} (L : LocalCAR F ν)
include L

theorem infinite : ¬ Module.Finite ℂ R := by
  apply g.infinite L.density (fun d => (L.ι d).toLinearMap)
  intro d a
  have h := L.trace d (star a * a)
  rw [map_mul, map_star (L.ι d)] at h
  exact h

theorem nonscalar : ∃ y, y ≠ algebraMap ℂ R (g.τ y) := by
  by_contra! h
  apply L.infinite
  apply Module.Finite.of_surjective (Algebra.linearMap ℂ R)
  exact fun y => ⟨g.τ y, (h y).symm⟩

theorem factor : Factor R := by
  refine ⟨?_, fun z hz => ⟨g.τ z, F.center ?_ z hz⟩⟩
  · obtain ⟨y, hy⟩ := L.nonscalar
    exact ⟨y, algebraMap ℂ R (g.τ y), hy⟩
  · intro t y hy
    obtain ⟨d,ρ,a,u,rfl,h⟩ := L.finite_modes t y hy
    exact ⟨Units.map ρ.toMonoidHom u, by simpa only [map_mul] using h⟩

theorem local_limit (d : ℕ) (A : Blocks d) (N : ℕ → ℕ) (hn : ∀ m, N m ≤ m)
    (h : Tendsto (fun m => (N m : ℝ) / m) atTop (𝓝 ν)) :
    Tendsto (fun m => (restrictN m (N m) A).trace / (m.choose (N m) : ℂ))
      atTop (𝓝 (g.τ (L.ι d A))) := by
  rw [L.trace]
  exact sector_limit A N hn ⟨L.density.1.le,L.density.2.le⟩ h

theorem outer {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ v : Rˣ, ∀ x, F.α t x = (v : R) * x * (↑(v⁻¹) : R) :=
  F.outer_time L.nonscalar ht
end LocalCAR

/-- Arveson spectral theory: singleton support implies trivial action,
the spectrum is symmetric for a star action, and is functorial under
conjugacy and reparametrization. These inputs apply before imposing
any mixing or scale covariance. -/
structure SpectralTheory (α : ℝ → R → R) where
  sp : (ℝ → R → R) → Set ℝ
  symmetric : ∀ r ∈ sp α, -r ∈ sp α
  singleton : sp α ⊆ {0} → ∀ t x, α t x = x
  conjugate : ∀ b : R ≃⋆ₐ[ℂ] R, sp (fun t x => b (α t (b.symm x))) = sp α
  speed : ∀ c : ℝ, 0 < c → ∀ r ∈ sp α, c*r ∈ sp (fun t => α (c*t))
  corner : R → Set ℝ
  whole : corner 1 = sp α

namespace SpectralTheory
variable {g : GNS R H} {F : FreeFlow g} {ν : ℝ}
def connes {α : ℝ → R → R} (S : SpectralTheory α) :=
  {w : ℝ | ∀ e : R, e ≠ 0 → star e = e → e*e = e →
    (∀ t, α t e = e) → w ∈ S.corner e}

theorem gamma [Nontrivial R] (S : SpectralTheory F.α)
    (h : S.sp F.α = Set.univ) : S.connes = Set.univ :=
  connes_full F.α (fun x hx => ⟨_, F.fixed x hx⟩) S.corner (S.whole.trans h)

end SpectralTheory
end
end EmergentSpaceTime
