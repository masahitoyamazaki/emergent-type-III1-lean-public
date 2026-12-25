import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Topology
namespace EmergentSpaceTime

/-- Probability of a *specified* local configuration. The guard handles
the impossible case j > N, where natural subtraction would silently truncate. -/
noncomputable def weight (m N d j : ℕ) : ℝ :=
  if j ≤ N then ((m-d).choose (N-j) : ℝ) / m.choose N else 0


theorem weight_eq {m N d j : ℕ} (hn : N ≤ m) (hd : d ≤ m) (hj : j ≤ d) :
    weight m N d j = (N.descFactorial j : ℝ) * (m-N).descFactorial (d-j) /
      m.descFactorial d := by
  unfold weight
  split
  next h =>
    by_cases h' : d-j ≤ m-N
    · have k : N-j ≤ m-d := by omega
      have e : (m-d).choose (N-j) * m.descFactorial d =
          N.descFactorial j * (m-N).descFactorial (d-j) * m.choose N := by
        apply Nat.eq_of_mul_eq_mul_left
          (Nat.mul_pos (Nat.factorial_pos (N-j)) (Nat.factorial_pos (m-N-(d-j))))
        calc
          _ = ((m-d).choose (N-j) * (N-j).factorial * (m-d-(N-j)).factorial) *
                m.descFactorial d := by rw [show m-d-(N-j) = m-N-(d-j) by omega]; ring
          _ = m.factorial := by rw [Nat.choose_mul_factorial_mul_factorial k,
                                     Nat.factorial_mul_descFactorial hd]
          _ = m.choose N * ((N-j).factorial * N.descFactorial j) *
                ((m-N-(d-j)).factorial * (m-N).descFactorial (d-j)) := by
            rw [Nat.factorial_mul_descFactorial h, Nat.factorial_mul_descFactorial h',
                Nat.choose_mul_factorial_mul_factorial hn]
          _ = _ := by ring
      apply (div_eq_div_iff _ _).2
      · exact_mod_cast e
      · exact_mod_cast (Nat.choose_pos hn).ne'
      · exact_mod_cast mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr hd)
    · rw [Nat.choose_eq_zero_of_lt (show m-d < N-j by omega),
          Nat.descFactorial_eq_zero_iff_lt.mpr (show m-N < d-j by omega)]
      simp
  next h =>
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show N < j by omega)]
    simp

private theorem falling_limit (N : ℕ → ℕ) {ν : ℝ} (hν : 0 ≤ ν)
    (h : Tendsto (fun m => (N m : ℝ) / m) atTop (𝓝 ν)) (k : ℕ) :
    Tendsto (fun m => ((N m).descFactorial k : ℝ) / (m : ℝ)^k) atTop (𝓝 (ν^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : Tendsto (fun m : ℕ => (k : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hl := (h.sub hz).max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [sub_zero, max_eq_left hν] at hl
    rw [pow_succ']
    refine (hl.mul ih).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have mp : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', ← sub_div]
    by_cases hk : k ≤ N m
    · rw [Nat.cast_sub hk, max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) mp.le)]
      ring
    · have hk' : (N m : ℝ) ≤ k := by exact_mod_cast (le_of_not_ge hk)
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk),
          max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk') mp.le)]
      simp

theorem weight_limit (N : ℕ → ℕ) (hn : ∀ m, N m ≤ m) {ν : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (h : Tendsto (fun m => (N m : ℝ) / m) atTop (𝓝 ν)) {d j : ℕ} (hj : j ≤ d) :
    Tendsto (fun m => weight m (N m) d j) atTop (𝓝 (ν^j * (1-ν)^(d-j))) := by
  have hi : Tendsto (fun m : ℕ => (m : ℝ) / m) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (div_self (by positivity : (m : ℝ) ≠ 0)).symm
  have hc := falling_limit (fun m => m-N m) (sub_nonneg.mpr hν.2)
    ((hi.sub h).congr' (Eventually.of_forall fun m => by simp only [Nat.cast_sub (hn m), sub_div])) (d-j)
  have hd := falling_limit (fun m => m) zero_le_one hi d
  rw [one_pow] at hd
  have ht := ((falling_limit N hν.1 h j).mul hc).div hd one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop d, eventually_gt_atTop 0] with m hm hp
  simp only [Pi.div_apply]
  rw [weight_eq (hn m) hm hj, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hj]
  apply div_div_div_cancel_right₀
  positivity


/-- The block traces may be complex and need not be positive. -/
theorem trace_limit (N : ℕ → ℕ) (hn : ∀ m, N m ≤ m) {ν : ℝ}
    (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (h : Tendsto (fun m => (N m : ℝ) / m) atTop (𝓝 ν))
    (d : ℕ) (T : ℕ → ℂ) :
    Tendsto (fun m => ∑ j ∈ Finset.range (d+1), (weight m (N m) d j : ℂ) * T j)
      atTop (𝓝 (∑ j ∈ Finset.range (d+1), ((ν^j * (1-ν)^(d-j) : ℝ) : ℂ) * T j)) := by
  apply tendsto_finset_sum
  intro j hj
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (weight_limit N hn hν h (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).mul_const _

/-- Mixing on the diagonal rules out every nonscalar periodic element.
The trace is evaluated in the algebra, not on the time parameter. -/
theorem periodic_scalar {A : Type*} [Ring A] [StarRing A]
    (α : ℝ → A → A) (τ : A → ℂ) (scalar : ℂ → A)
    (mix : ∀ x, Tendsto (fun t => τ (star x * α t x)) atTop
      (𝓝 (star (τ x) * τ x)))
    (faithful : ∀ x, τ (star x * x) = star (τ x) * τ x → x = scalar (τ x))
    (x : A) (times : ℕ → ℝ) (ht : Tendsto times atTop atTop)
    (fixed : ∀ n, α (times n) x = x) : x = scalar (τ x) := by
  apply faithful
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ((mix x).comp ht)
  exact Eventually.of_forall fun n => by simp [Function.comp, fixed n]

section Dynamics
variable {A : Type*} [Ring A] [StarRing A]
  (α : ℝ → A → A) (τ : A → ℂ) (scalar : ℂ → A)
  (mix : ∀ x, Tendsto (fun t => τ (star x * α t x)) atTop
    (𝓝 (star (τ x) * τ x)))
  (faithful : ∀ x, τ (star x * x) = star (τ x) * τ x → x = scalar (τ x))

include mix faithful

theorem ergodic (x : A) (fixed : ∀ t, α t x = x) : x = scalar (τ x) :=
  periodic_scalar α τ scalar mix faithful x (fun n => n) tendsto_natCast_atTop_atTop
    (fun _ => fixed _)

/-- Outerness even with respect to invertible implementers.
Nontriviality is witnessed by a single nonscalar element. -/
theorem outer (zero : ∀ x, α 0 x = x)
    (add : ∀ s t x, α (s+t) x = α s (α t x))
    (comm : ∀ c x, scalar c * x = x * scalar c)
    (nontriv : ∃ y, y ≠ scalar (τ y)) {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ v : Aˣ, ∀ x, α t x = (v : A) * x * (↑(v⁻¹) : A) := by
  have per : ∀ x, α t x = x → x = scalar (τ x) := by
    intro x hx
    have hpos : 0 < |t| := abs_pos.mpr ht
    have habs : α |t| x = x := by
      rcases lt_or_gt_of_ne ht with neg | pos
      · rw [abs_of_neg neg]
        calc
          _ = α (-t) (α t x) := by rw [hx]
          _ = x := by rw [← add, neg_add_cancel, zero]
      · rwa [abs_of_pos pos]
    apply periodic_scalar α τ scalar mix faithful x (fun n => (n : ℝ)*|t|)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
    intro n
    induction n with
    | zero => simpa using zero x
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, add, habs, ih]
  rintro ⟨v, hv⟩
  have hs := per (v : A) (by rw [hv, mul_assoc]; simp)
  obtain ⟨y,hy⟩ := nontriv
  apply hy
  apply per
  have hcomm : (v : A) * y = y * (v : A) := by rw [hs, comm]
  rw [hv, hcomm, mul_assoc]
  simp

/-- Connes--Takesaki and dual fixed points are explicit hypotheses.
Covariance is expressed in intertwining form using units. -/
theorem crossed_center {B : Type*} [Ring B]
    (π : A → B) (inj : Function.Injective π)
    (u : ℝ → Bˣ) (cov : ∀ t x, π (α t x) * ↑(u t) = ↑(u t) * π x)
    (dual : ℝ → B → B) (Γ : Set ℝ)
    (ct : ∀ k ∈ Γ, ∀ z : B, (∀ b, z*b = b*z) → dual k z = z)
    (dualFixed : ∀ z, (∀ k, dual k z = z) → ∃ x, π x = z)
    (full : Γ = Set.univ) (z : B) (central : ∀ b, z*b = b*z) :
    ∃ c, z = π (scalar c) := by
  obtain ⟨x,rfl⟩ := dualFixed z (fun k => ct k (by rw [full]; trivial) z central)
  have fixed : ∀ t, α t x = x := by
    intro t
    apply inj
    have h := (cov t x).trans (central ↑(u t)).symm
    have e := congrArg (fun b : B => b * ↑((u t)⁻¹)) h
    simpa [mul_assoc] using e
  exact ⟨τ x, congrArg π (ergodic α τ scalar mix faithful x fixed)⟩

end Dynamics

/-- The modular action fixes central elements. If the core is a factor,
central elements of the original algebra must already be scalar.
The generation hypothesis is the commutant test for the core. -/
theorem center_of_core {M C : Type*} [Ring M] [Ring C]
    (scalar : ℂ → M) (ι : M →+* C) (inj : Function.Injective ι)
    (σ : ℝ → M → M) (u : ℝ → C)
    (cov : ∀ t x, ι (σ t x) * u t = u t * ι x)
    (modular : ∀ z, (∀ b, z*b = b*z) → ∀ t, σ t z = z)
    (gen : ∀ w : C, (∀ x, w * ι x = ι x * w) → (∀ t, w * u t = u t * w) →
      ∀ b, w*b = b*w)
    (factor : ∀ w : C, (∀ b, w*b = b*w) → ∃ c, w = ι (scalar c))
    (z : M) (hz : ∀ b, z*b = b*z) : ∃ c, z = scalar c := by
  have central : ∀ b, ι z * b = b * ι z := by
    apply gen
    · intro x
      rw [← map_mul, hz, map_mul]
    · intro t
      simpa only [modular z hz t] using cov t z
  obtain ⟨c,hc⟩ := factor _ central
  exact ⟨c, inj hc⟩

/-- The only nonzero fixed projection is 1. This is the corner
intersection in the definition of the Connes spectrum. -/
theorem connes_full {A : Type*} [Ring A] [Nontrivial A] [StarRing A] [Algebra ℂ A]
    (α : ℝ → A → A)
    (erg : ∀ x, (∀ t, α t x = x) → ∃ c, x = algebraMap ℂ A c)
    (corner : A → Set ℝ) (full : corner 1 = Set.univ) :
    {w : ℝ | ∀ e : A, e ≠ 0 → star e = e → e*e = e →
      (∀ t, α t e = e) → w ∈ corner e} = Set.univ := by
  have onlyOne : ∀ e : A, e ≠ 0 → e*e = e → (∀ t, α t e = e) → e = 1 := by
    intro e ne idemp fixed
    obtain ⟨c,rfl⟩ := erg e fixed
    have hc : c ≠ 0 := by intro h; apply ne; rw [h, map_zero]
    have h : c*c = c := by
      apply (algebraMap ℂ A).injective
      rw [map_mul, idemp]
    have hc1 : c = 1 := mul_left_cancel₀ hc (by rw [h, mul_one])
    rw [hc1, map_one]
  apply Set.eq_univ_of_forall
  intro w e ne _ idemp fixed
  rw [onlyOne e ne idemp fixed, full]
  trivial

end EmergentSpaceTime
