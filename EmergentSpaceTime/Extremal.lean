import EmergentSpaceTime.Pascal
import Mathlib.Data.Matrix.Basis

/-!
Extremality of the trace `state ν` on the Pascal tower, without dynamics.
A compatible family of tracial functionals which is bounded in the L² norm
of `state ν` is a multiple of `state ν`. This is the kinematical input for
factoriality (the Hewitt--Savage / Vershik--Kerov statement).
-/
namespace EmergentSpaceTime
open Matrix Finset
noncomputable section

/-- The rank-one projection onto one basis state of the `j`-particle block. -/
def modeProj {d : ℕ} (j : ℕ) (i : Fin (d.choose j)) : Blocks d :=
  Pi.single j (Matrix.single i i 1)

/-- Binomial average at level `d`. -/
def avg (ν : ℝ) (d : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (d+1), (d.choose j : ℝ) * prob ν d j * F j

theorem prob_succ_left (ν : ℝ) {d j : ℕ} (h : j ≤ d) :
    prob ν (d+1) j = (1-ν) * prob ν d j := by
  unfold prob
  rw [show d+1-j = (d-j)+1 by omega, pow_succ]
  ring

theorem prob_succ_right (ν : ℝ) (d j : ℕ) :
    prob ν (d+1) (j+1) = ν * prob ν d j := by
  unfold prob
  rw [Nat.succ_sub_succ, pow_succ]
  ring

theorem prob_pos {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (d j : ℕ) : 0 < prob ν d j :=
  mul_pos (pow_pos hν.1 _) (pow_pos (sub_pos.mpr hν.2) _)

theorem avg_succ (ν : ℝ) (d : ℕ) (F : ℕ → ℝ) :
    avg ν (d+1) F = avg ν d (fun j => (1-ν) * F j + ν * F (j+1)) := by
  unfold avg
  rw [Finset.sum_range_succ' _ (d+1)]
  have key : ∀ j ∈ range (d+1),
      ((d+1).choose (j+1) : ℝ) * prob ν (d+1) (j+1) * F (j+1) =
        (d.choose j : ℝ) * prob ν d j * (ν * F (j+1)) +
        (d.choose (j+1) : ℝ) * prob ν (d+1) (j+1) * F (j+1) := by
    intro j _
    rw [Nat.choose_succ_succ, prob_succ_right]
    push_cast
    ring
  rw [sum_congr rfl key, sum_add_distrib]
  have tail : ∑ j ∈ range (d+1), (d.choose (j+1) : ℝ) * prob ν (d+1) (j+1) * F (j+1) +
      ((d+1).choose 0 : ℝ) * prob ν (d+1) 0 * F 0 =
      ∑ j ∈ range (d+1), (d.choose j : ℝ) * prob ν d j * ((1-ν) * F j) := by
    have e := Finset.sum_range_succ' (fun k => (d.choose k : ℝ) * prob ν (d+1) k * F k) (d+1)
    simp only [Nat.choose_zero_right] at e ⊢
    rw [← e, Finset.sum_range_succ, Nat.choose_succ_self]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j hj
    rw [prob_succ_left ν (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring
  rw [add_assoc, tail, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem avg_mono {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ) {F G : ℕ → ℝ}
    (h : ∀ j, j ≤ d → F j ≤ G j) : avg ν d F ≤ avg ν d G := by
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (h j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (mul_nonneg (Nat.cast_nonneg _) (prob_pos hν d j).le)

theorem avg_congr (ν : ℝ) (d : ℕ) {F G : ℕ → ℝ}
    (h : ∀ j, j ≤ d → F j = G j) : avg ν d F = avg ν d G :=
  sum_congr rfl fun j hj => by rw [h j (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem convex_identity (ν : ℝ) (x y : ℂ) :
    (1-ν) * ‖x‖^2 + ν * ‖y‖^2 =
      ‖((1-ν : ℝ) : ℂ) * x + (ν : ℂ) * y‖^2 + ν * (1-ν) * ‖y - x‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- Bounded harmonic functions on the Pascal graph are constant. Only an
L² bound is required. -/
theorem harmonic_const {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (h : ℕ → ℕ → ℂ)
    (harm : ∀ d j, j ≤ d →
      h d j = ((1-ν : ℝ) : ℂ) * h (d+1) j + (ν : ℂ) * h (d+1) (j+1))
    (B : ℝ) (bound : ∀ d, avg ν d (fun j => ‖h d j‖^2) ≤ B) :
    ∀ d j, j ≤ d → h d j = h 0 0 := by
  have h1 := hν.1
  have h2 := sub_pos.mpr hν.2
  let V := fun d => avg ν d (fun j => ‖h d j‖^2)
  let D := fun d => avg ν d (fun j => ‖h (d+1) (j+1) - h (d+1) j‖^2)
  have stepV : ∀ d, V (d+1) = V d + ν * (1-ν) * D d := by
    intro d
    change avg ν (d+1) _ = avg ν d _ + ν * (1-ν) * avg ν d _
    rw [avg_succ]
    unfold avg
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    beta_reduce
    rw [convex_identity, ← harm d j (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring
  have Dnonneg : ∀ d, 0 ≤ D d := by
    intro d
    apply sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (prob_pos hν d j).le) (sq_nonneg _)
  have stepD : ∀ d, D d ≤ D (d+1) := by
    intro d
    change avg ν d _ ≤ avg ν (d+1) _
    rw [avg_succ]
    apply avg_mono hν
    intro j hj
    beta_reduce
    rw [convex_identity]
    have e : h (d+1) (j+1) - h (d+1) j =
        ((1-ν : ℝ) : ℂ) * (h (d+1+1) (j+1) - h (d+1+1) j) +
          (ν : ℂ) * (h (d+1+1) (j+1+1) - h (d+1+1) (j+1)) := by
      rw [harm (d+1) (j+1) (by omega), harm (d+1) j (by omega)]
      ring
    rw [← e]
    linarith [mul_nonneg (mul_nonneg h1.le h2.le)
      (sq_nonneg ‖h (d+1+1) (j+1+1) - h (d+1+1) (j+1) - (h (d+1+1) (j+1) - h (d+1+1) j)‖)]
  have Dmono : ∀ d n, D d ≤ D (d+n) := by
    intro d n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (stepD _)
  have grow : ∀ d n : ℕ, V d + n * (ν * (1-ν) * D d) ≤ V (d+n) := by
    intro d n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc, stepV, Nat.cast_succ]
      nlinarith [Dmono d n, mul_pos h1 h2]
  have Vnonneg : ∀ d, 0 ≤ V d := by
    intro d
    apply sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (prob_pos hν d j).le) (sq_nonneg _)
  have Dzero : ∀ d, D d = 0 := by
    intro d
    apply le_antisymm _ (Dnonneg d)
    by_contra hpos
    rw [not_le] at hpos
    have c := mul_pos (mul_pos h1 h2) hpos
    obtain ⟨n,hn⟩ := exists_nat_gt (B / (ν * (1-ν) * D d))
    have := (div_lt_iff₀ c).mp hn
    linarith [grow d n, bound (d+n), Vnonneg d]
  have flat : ∀ d j, j ≤ d → h (d+1) (j+1) = h (d+1) j := by
    intro d j hj
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (prob_pos hν d j).le) (sq_nonneg _))).mp (Dzero d)
      j (mem_range.mpr (by omega))
    have cp : (0 : ℝ) < d.choose j := by exact_mod_cast Nat.choose_pos hj
    have := (mul_eq_zero.mp z).resolve_left (mul_pos cp (prob_pos hν d j)).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this))
  have row : ∀ d j, j ≤ d+1 → h (d+1) j = h (d+1) 0 := by
    intro d j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [flat d j (by omega), ih (by omega)]
  have col : ∀ d, h d 0 = h 0 0 := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← ih, harm d 0 (Nat.zero_le _), flat d 0 (Nat.zero_le _)]
      push_cast
      ring
  intro d j hj
  cases d with
  | zero => rw [Nat.le_zero.mp hj]
  | succ d => rw [row d j hj, col]

/-- A tracial functional on a full matrix algebra is a multiple of the trace. -/
theorem tracial_matrix {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (tr : ∀ M N, g (M*N) = g (N*M)) (i0 : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    g M = g (single i0 i0 1) * M.trace := by
  have unit : ∀ i k, g (single i k 1) = if i = k then g (single i0 i0 1) else 0 := by
    intro i k
    have e : single i k (1 : ℂ) = single i i0 1 * single i0 k 1 := by simp
    rw [e, tr]
    by_cases h : i = k
    · subst h; simp
    · rw [if_neg h, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h)]; simp
  have entry : ∀ i k, g (single i k (M i k)) =
      M i k * (if i = k then g (single i0 i0 1) else 0) := by
    intro i k
    rw [← unit, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum, entry, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Matrix.trace, Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_comm _ _

variable {d : ℕ}

/-- A rank one projection in the block `j`. -/
def unitBlock (d j : ℕ) : Blocks d :=
  if h : 0 < d.choose j then modeProj j ⟨0,h⟩ else 0

theorem blocks_decomp (a : Blocks d) : a = ∑ j ∈ range (d+1), Pi.single j (a j) := by
  funext k
  rw [Finset.sum_apply]
  by_cases hk : k ≤ d
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; exact Pi.single_eq_of_ne (Ne.symm hj) _
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
  · ext i
    have hi := i.isLt
    have he := Nat.choose_eq_zero_of_lt (by omega : d < k)
    omega

theorem tracial_blocks (f : Blocks d →ₗ[ℂ] ℂ) (tr : ∀ a b, f (a*b) = f (b*a))
    (a : Blocks d) :
    f a = ∑ j ∈ range (d+1), f (unitBlock d j) * (a j).trace := by
  conv_lhs => rw [blocks_decomp a]
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  have pos : 0 < d.choose j := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  let g : Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ →ₗ[ℂ] ℂ :=
    f.comp (LinearMap.single ℂ (fun j => Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ) j)
  have gt : ∀ M N, g (M*N) = g (N*M) := by
    intro M N
    change f (Pi.single j (M*N)) = f (Pi.single j (N*M))
    rw [Pi.single_mul, Pi.single_mul, tr]
  have e := tracial_matrix g gt ⟨0,pos⟩ (a j)
  have u : unitBlock d j = Pi.single j (single ⟨0,pos⟩ ⟨0,pos⟩ 1) := by
    unfold unitBlock
    rw [dif_pos pos]
    rfl
  rw [u]
  exact e

theorem unit_trace {j : ℕ} (hj : j ≤ d) (k : ℕ) :
    (unitBlock d j k).trace = if k = j then 1 else 0 := by
  have pos : 0 < d.choose j := Nat.choose_pos hj
  unfold unitBlock
  rw [dif_pos pos]
  by_cases h : k = j
  · subst h; simp [modeProj]
  · simp [modeProj, h]

theorem mult_step (d n j : ℕ) :
    (mult (d+1) n d j : ℂ) = (if n = j then 1 else 0) + (if n = j+1 then 1 else 0) := by
  unfold mult
  rw [Nat.add_sub_cancel_left]
  by_cases h1 : n = j
  · subst h1; simp
  by_cases h2 : n = j+1
  · subst h2; simp
  rw [if_neg h1, if_neg h2]
  split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · simp

/-- Extremality of `state ν`: a compatible family of tracial functionals
dominated in L² is proportional to `state ν`. -/
theorem extremal {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (f : ∀ d, Blocks d →ₗ[ℂ] ℂ)
    (tr : ∀ d a b, f d (a*b) = f d (b*a))
    (compat : ∀ d a, f (d+1) (pascal d a) = f d a)
    (B : ℝ) (bound : ∀ d a, ‖f d a‖^2 ≤ B * (state ν (star a * a)).re) :
    ∀ d a, f d a = f d 1 * state ν a := by
  let c := fun d j => f d (unitBlock d j)
  let h := fun d j => c d j / (prob ν d j : ℂ)
  have pp : ∀ d j, (prob ν d j : ℂ) ≠ 0 := fun d j => by
    exact_mod_cast (prob_pos hν d j).ne'
  have crec : ∀ d j, j ≤ d → c d j = c (d+1) j + c (d+1) (j+1) := by
    intro d j hj
    change f d (unitBlock d j) = _
    rw [← compat, tracial_blocks (f (d+1)) (tr (d+1))]
    have t : ∀ n, ((pascal d (unitBlock d j)) n).trace = (mult (d+1) n d j : ℂ) := by
      intro n
      change (nextBlock (unitBlock d j) n).trace = _
      rw [next_trace]
      simp only [unit_trace hj, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos (mem_range.mpr (by omega))]
    simp only [t, mult_step, mul_add, mul_ite, mul_one, mul_zero]
    rw [sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega))]
  have harm : ∀ d j, j ≤ d →
      h d j = ((1-ν : ℝ) : ℂ) * h (d+1) j + (ν : ℂ) * h (d+1) (j+1) := by
    intro d j hj
    change c d j / _ = _ * (c (d+1) j / _) + _ * (c (d+1) (j+1) / _)
    rw [crec d j hj, prob_succ_left ν hj, prob_succ_right]
    have a1 : ((1-ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hν.2).ne'
    have a2 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.1.ne'
    have a3 := pp d j
    push_cast
    push_cast at a1
    field_simp
  have vb : ∀ d, avg ν d (fun j => ‖h d j‖^2) ≤ max B 0 := by
    intro d
    set V := avg ν d (fun j => ‖h d j‖^2) with hV
    let ζ : Blocks d := fun j => (star (h d j)) • 1
    have e1 : f d ζ = (V : ℂ) := by
      rw [tracial_blocks (f d) (tr d), hV]
      unfold avg
      push_cast
      apply sum_congr rfl
      intro j _
      change c d j * ((star (h d j)) • (1 : Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ)).trace = _
      rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
        show c d j = h d j * (prob ν d j : ℂ) from (div_mul_cancel₀ _ (pp d j)).symm,
        ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
      simp only [Complex.star_def]
      ring
    have e2 : state ν (star ζ * ζ) = (V : ℂ) := by
      rw [hV]
      unfold avg state
      push_cast
      apply sum_congr rfl
      intro j _
      have m : (star ζ * ζ) j = (star (h d j) * h d j) •
          (1 : Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ) := by
        change star ((star (h d j)) • (1 : Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ)) *
          ((star (h d j)) • (1 : Matrix (Fin (d.choose j)) (Fin (d.choose j)) ℂ)) = _
        rw [star_smul, star_one, star_star, smul_mul_smul_comm, mul_one, mul_comm]
      have ns : star (h d j) * h d j = (‖h d j‖ : ℂ)^2 := Complex.conj_mul' _
      rw [m, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      unfold prob
      push_cast
      linear_combination ((ν : ℂ)^j * (1 - (ν : ℂ))^(d-j) * (d.choose j : ℂ)) * ns
    have Vn : 0 ≤ V := by
      apply sum_nonneg
      intro j _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (prob_pos hν d j).le) (sq_nonneg _)
    have b := bound d ζ
    rw [e1, e2, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Vn] at b
    rcases Vn.eq_or_lt with z | pos
    · rw [← z]; exact le_max_right _ _
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have const := harmonic_const hν h harm _ vb
  intro d a
  have val : ∀ x : Blocks d, f d x = h 0 0 * state ν x := by
    intro x
    rw [tracial_blocks (f d) (tr d)]
    unfold state
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have e := const d j (Nat.le_of_lt_succ (mem_range.mp hj))
    change c d j / _ = _ at e
    change c d j * _ = _
    rw [← e, ← mul_assoc]
    congr 1
    rw [div_mul_eq_mul_div, mul_div_assoc]
    unfold prob
    rw [div_self (by exact_mod_cast (prob_pos hν d j).ne'), mul_one]
  rw [val a, val 1, state_one, mul_one]

end
end EmergentSpaceTime
