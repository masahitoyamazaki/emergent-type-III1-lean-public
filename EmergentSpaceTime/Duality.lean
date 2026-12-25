import EmergentSpaceTime.Types

/-!
The type of the first crossed product from the dual trace and Takesaki
duality. No trace-scaling flow is used.
-/
namespace EmergentSpaceTime
noncomputable section
variable {R H N L : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Ring N] [StarRing N] [Algebra ℂ N]
  [Ring L] [StarRing L] [Algebra ℂ L]
  {g : GNS R H} {F : FreeFlow g} {S : SpectralTheory F.α} {P : Crossed S N}

/-- Trace theory for the dual trace. The last field is uniqueness of the
trace on a finite factor. -/
structure TraceTheory (T : DualTrace P) : Prop where
  zero : T.τ 0 = 0
  spectral : ∀ r : ℝ, 0 < r → Proj (T.proj (fun t => P.u t) r)
  mono : ∀ p, Proj p → T.τ p ≤ T.τ 1
  finite : ∀ p, Proj p → T.τ p ≠ ⊤ → FinProj p
  finite_unit : Factor N → FinProj (1 : N) → T.τ 1 ≠ ⊤

/-- The spectral projections of the Hamiltonian have arbitrarily large trace. -/
theorem TraceTheory.unit {T : DualTrace P} (Q : TraceTheory T) : T.τ 1 = ⊤ := by
  by_contra h
  have b := Q.mono _ (Q.spectral ((T.τ 1).toReal + 1) (by positivity))
  rw [T.pl _ (by positivity)] at b
  have c := (ENNReal.ofReal_le_iff_le_toReal h).mp b
  linarith

/-- The crossed product of `N` by the dual action of `ℝ`. The field
`takesaki` is Takesaki duality together with the factoriality of
`R ⊗ B(L²(ℝ))`. The field `typeI` says that an action of `ℝ` on a
type I factor is implemented by a unitary representation in the factor. -/
structure DualCrossed (P : Crossed S N) (L : Type*) [Ring L] [StarRing L] [Algebra ℂ L] where
  π : N →⋆ₐ[ℂ] L
  v : ℝ → Lˣ
  v_add : ∀ k l, v (k + l) = v k * v l
  cov : ∀ k z, π (P.dual k z) * (v k : L) = (v k : L) * π z
  gen : ∀ w : L, (∀ z, w * π z = π z * w) → (∀ k, w * (v k : L) = (v k : L) * w) →
    ∀ b, w*b = b*w
  bidual : ℝ → L ≃⋆ₐ[ℂ] L
  bidual_fixed : ∀ s z, bidual s (π z) = π z
  character : ∀ s k : ℝ, bidual s (v k : L) = Complex.exp ((s*k : ℝ) * Complex.I) • (v k : L)
  takesaki : Factor R → Factor L
  typeI : Factor N → (∃ p : N, Atom p) → ∃ w : ℝ → Nˣ,
    (∀ k, star (w k : N) = ↑((w k)⁻¹)) ∧ (∀ k l, w (k + l) = w k * w l) ∧
    ∀ k z, P.dual k z = (w k : N) * z * (↑((w k)⁻¹) : N)

/-- If the dual action were implemented in `N`, its crossed product
would have a nontrivial center. -/
theorem DualCrossed.no_atom (D : DualCrossed P L) (hr : Factor R) (hn : Factor N) :
    ¬ ∃ p : N, Atom p := by
  intro ha
  obtain ⟨w,_,wadd,impl⟩ := D.typeI hn ha
  obtain ⟨nt,center⟩ := D.takesaki hr
  let z : L := D.π (↑((w 1)⁻¹) : N) * (D.v 1 : L)
  have wcomm (l : ℝ) : (w l : N) * (↑((w 1)⁻¹) : N) = (↑((w 1)⁻¹) : N) * (w l : N) := by
    have e : w l * w 1 = w 1 * w l := by rw [← wadd, ← wadd, add_comm]
    have e' : w l * (w 1)⁻¹ = (w 1)⁻¹ * w l := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, e, inv_mul_cancel_left]
    simpa using congrArg (fun a : Nˣ => (a : N)) e'
  have base : ∀ x, z * D.π x = D.π x * z := by
    intro x
    change D.π _ * (D.v 1 : L) * D.π x = D.π x * (D.π _ * (D.v 1 : L))
    rw [mul_assoc, ← D.cov, impl, ← mul_assoc, ← map_mul, ← mul_assoc (D.π x), ← map_mul]
    congr 2
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  have time : ∀ l, z * (D.v l : L) = (D.v l : L) * z := by
    intro l
    change D.π _ * (D.v 1 : L) * (D.v l : L) = (D.v l : L) * (D.π _ * (D.v 1 : L))
    have e : (D.v 1 : L) * (D.v l : L) = (D.v l : L) * (D.v 1 : L) := by
      rw [← Units.val_mul, ← Units.val_mul, ← D.v_add, ← D.v_add, add_comm]
    have f : P.dual l (↑((w 1)⁻¹) : N) = ↑((w 1)⁻¹) := by
      rw [impl, wcomm, mul_assoc, Units.mul_inv, mul_one]
    rw [← mul_assoc (D.v l : L), ← D.cov, f, mul_assoc, mul_assoc, e]
  obtain ⟨c,hc⟩ := center z (D.gen z base time)
  have fixed : D.bidual Real.pi z = z := by
    rw [hc, AlgHomClass.commutes]
  have flip : D.bidual Real.pi z = -z := by
    change D.bidual Real.pi (D.π _ * (D.v 1 : L)) = -(D.π _ * (D.v 1 : L))
    rw [map_mul, D.bidual_fixed, D.character, mul_one, Complex.exp_pi_mul_I, neg_smul,
      one_smul, mul_neg]
  have unit : IsUnit z := ((w 1)⁻¹.isUnit.map D.π).mul (D.v 1).isUnit
  have two : (2 : ℂ) • z = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← fixed]
    rw [flip, neg_add_cancel]
  exact unit.ne_zero ((smul_eq_zero.mp two).resolve_left two_ne_zero)

/-- The first crossed product is of type II∞. -/
theorem typeIIinf_of_duality {T : DualTrace P} (Q : TraceTheory T) (D : DualCrossed P L)
    (hr : Factor R) (hn : Factor N) : IIinf N := by
  have hp : T.τ (T.proj (fun t => P.u t) 1) = 1 := (T.pl 1 one_pos).trans ENNReal.ofReal_one
  refine ⟨hn, fun h => Q.finite_unit hn h Q.unit, ⟨T.proj (fun t => P.u t) 1, ?_, ?_⟩,
    D.no_atom hr hn⟩
  · intro e
    rw [e, Q.zero] at hp
    exact zero_ne_one hp
  · exact Q.finite _ (Q.spectral 1 one_pos) (by rw [hp]; simp)
end
end EmergentSpaceTime
