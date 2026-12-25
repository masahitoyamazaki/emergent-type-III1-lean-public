import EmergentSpaceTime.Bogoliubov
import EmergentSpaceTime.Regular

namespace EmergentSpaceTime
open Filter Topology
noncomputable section
variable {R H I K N : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [Ring N] [StarRing N] [Algebra ℂ N]

/-- Covariance, dual fixed point theorem and the kernel theorem.
The kernel theorem is needed only in one direction. -/
structure Crossed {g : GNS R H} {F : FreeFlow g} (S : SpectralTheory F.α)
    (N : Type*) [Ring N] [StarRing N] [Algebra ℂ N] where
  π : R →⋆ₐ[ℂ] N
  faithful : Function.Injective π
  u : ℝ → Nˣ
  u_unitary : ∀ t, star (u t : N) = ↑((u t)⁻¹)
  u_zero : u 0 = 1
  u_add : ∀ s t, u (s + t) = u s * u t
  cov : ∀ t x, π (F.α t x) * ↑(u t) = ↑(u t) * π x
  dual : ℝ → N ≃⋆ₐ[ℂ] N
  kernel : ∀ k ∈ S.connes, ∀ z : N, (∀ b, z*b = b*z) → dual k z = z
  fixed : ∀ z, (∀ k, dual k z = z) → ∃ x, π x = z

variable {g : GNS R H} {F : FreeFlow g} {ν : ℝ}
  {S : SpectralTheory F.α}
theorem first_factor [Nontrivial R] (P : Crossed S N)
    (full : S.sp F.α = Set.univ) : Factor N := by
  have gamma := S.gamma full
  refine ⟨P.faithful.nontrivial, fun z hz => ?_⟩
  obtain ⟨c,hc⟩ := crossed_center F.α g.τ (algebraMap ℂ R)
    F.diagonal g.variance_zero P.π P.faithful P.u P.cov
    (fun k => P.dual k) S.connes P.kernel P.fixed gamma z hz
  exact ⟨c,hc.trans (P.π.commutes c)⟩

/-- The standard functorial extension of a covariant pair to a crossed
product. Uniqueness is the normal generator test. -/
structure Extension (P : Crossed S N) where
  extend : ∀ (b : R ≃⋆ₐ[ℂ] R) (c : ℝ), 0 < c →
    (∀ t x, b (F.α t x) = F.α (c*t) (b x)) →
    ∃ θ : N ≃⋆ₐ[ℂ] N, (∀ x, θ (P.π x) = P.π (b x)) ∧
      ∀ t, θ ↑(P.u t) = ↑(P.u (c*t))
  unique : ∀ a b : N ≃⋆ₐ[ℂ] N, (∀ x, a (P.π x) = b (P.π x)) →
    (∀ t, a ↑(P.u t) = b ↑(P.u t)) → a = b

variable {P : Crossed S N}
namespace Extension
variable (E : Extension P) (D : Lift I K F)
def θ (s : ℝ) : N ≃⋆ₐ[ℂ] N :=
  (E.extend (D.scale s) _ (Real.exp_pos (2*s)) (D.covariance s)).choose

theorem onBase (s : ℝ) (x : R) : E.θ D s (P.π x) = P.π (D.scale s x) :=
  (E.extend (D.scale s) _ (Real.exp_pos (2*s)) (D.covariance s)).choose_spec.1 x
theorem onTime (s t : ℝ) : E.θ D s ↑(P.u t) = ↑(P.u (Real.exp (2*s)*t)) :=
  (E.extend (D.scale s) _ (Real.exp_pos (2*s)) (D.covariance s)).choose_spec.2 t

theorem zero : E.θ D 0 = 1 := by
  apply E.unique
  · intro x; rw [E.onBase, D.scale_zero]; rfl
  · intro t; rw [E.onTime, mul_zero, Real.exp_zero, one_mul]; rfl
theorem add (s t : ℝ) : E.θ D (s+t) = E.θ D s * E.θ D t := by
  apply E.unique
  · intro x
    change _ = E.θ D s (E.θ D t (P.π x))
    rw [E.onBase, E.onBase, E.onBase, D.scale_add]
    rfl
  · intro r
    change _ = E.θ D s (E.θ D t ↑(P.u r))
    rw [E.onTime,E.onTime,E.onTime,mul_add,Real.exp_add,mul_assoc]

end Extension

/-- A normal semifinite trace, evaluated on the positive cone. Values
off the cone do not enter the argument. The spectral calculus and
Plancherel formula are stated separately from uniqueness. -/
def Positive {B : Type*} [Ring B] [StarRing B] (x : B) := ∃ y, x = star y * y
structure DualTrace (P : Crossed S N) where
  τ : N → ENNReal
  proj : (ℝ → N) → ℝ → N
  pos : Positive (proj (fun t => P.u t) 1)
  pl : ∀ r : ℝ, 0 < r → τ (proj (fun t => P.u t) r) = ENNReal.ofReal r
  natural : ∀ (a : N ≃⋆ₐ[ℂ] N) r, a (proj (fun t => P.u t) r) =
    proj (fun t => a ↑(P.u t)) r
  speed : ∀ c : ℝ, 0 < c → ∀ r, proj (fun t => P.u (c*t)) r =
    proj (fun t => P.u t) (r/c)
  unique : Factor N → ∀ a : N ≃⋆ₐ[ℂ] N, ∃ c : ENNReal,
    ∀ x, Positive x → τ (a x) = c * τ x

namespace DualTrace
variable (T : DualTrace P) (E : Extension P) (D : Lift I K F)

theorem scaling (hn : Factor N) (s : ℝ) (x : N) (hx : Positive x) :
    T.τ (E.θ D s x) = ENNReal.ofReal (Real.exp (-2*s)) * T.τ x := by
  obtain ⟨c,hc⟩ := T.unique hn (E.θ D s)
  have h := hc _ T.pos
  have e := interval_scale (fun t => (P.u t : N)) (fun r => E.θ D r)
    T.proj (fun r => T.natural (E.θ D r)) T.speed (E.onTime D) s
  change E.θ D s _ = _ at e
  rw [e,T.pl _ (Real.exp_pos _),T.pl _ one_pos,ENNReal.ofReal_one,mul_one] at h
  rw [hc _ hx, h]

theorem outer (hn : Factor N)
    (innerTrace : ∀ (v : Nˣ), star (v : N) = ↑(v⁻¹) →
      ∀ x : N, Positive x → T.τ ((v : N) * x * star (v : N)) = T.τ x)
    {s : ℝ} (hs : s ≠ 0) :
    ¬ ∃ v : Nˣ, star (v : N) = ↑(v⁻¹) ∧ ∀ x, E.θ D s x = (v : N) * x * star (v : N) := by
  rintro ⟨v,hv,h⟩
  have e := T.scaling E D hn s _ T.pos
  rw [h,innerTrace v hv _ T.pos,T.pl _ one_pos,ENNReal.ofReal_one,mul_one] at e
  have k := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (Real.exp_pos _).le] at k
  rw [← Real.exp_zero] at k
  exact hs (by linarith [Real.exp_injective k])

end DualTrace
end
end EmergentSpaceTime
