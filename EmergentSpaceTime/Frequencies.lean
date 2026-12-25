import EmergentSpaceTime.QuasiFree

/-!
The Arveson and Connes spectra of the time evolution from the energy
differences of the one-particle Hamiltonian. The argument uses wave
packets `a*(f) a(h)`. No scale invariance is assumed.
-/
namespace EmergentSpaceTime
open Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace Pointwise
noncomputable section
variable {R H E : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {α : ℝ → R → R} {words : Set R} {ν : ℝ} {g : GNS R H}

/-- Fourier transform `∫ k(t) exp(itx) dt`, in the convention of the paper. -/
def transform (k : ℝ → ℂ) (x : ℝ) : ℂ := ∫ t : ℝ, k t * Complex.exp ((t*x : ℝ) * Complex.I)

/-- The vector `f` has spectral support in `K` with respect to
`u t = exp(ith)`. Only matrix elements of `u` enter, so the unbounded
operator `h` is not needed. -/
def SupportedIn (u : ℝ → E ≃ₗᵢ[ℂ] E) (f : E) (K : Set ℝ) : Prop :=
  ∀ k : ℝ → ℂ, Integrable k → (∀ x ∈ K, transform k x = 0) →
    ∀ p : E, ∫ t : ℝ, k t * ⟪p, u t f⟫_ℂ = 0

/-- The spectrum `σ(h)` of the generator of `u t = exp(ith)`: energies
with nonzero wave packets in every neighbourhood. -/
def energySpectrum (u : ℝ → E ≃ₗᵢ[ℂ] E) : Set ℝ :=
  {x | ∀ δ > (0 : ℝ), ∃ f : E, f ≠ 0 ∧ SupportedIn u f (Set.Icc (x-δ) (x+δ))}

/-- The assumption of Section 4 on the energy differences. -/
def DenseDifferences (u : ℝ → E ≃ₗᵢ[ℂ] E) : Prop :=
  Dense (energySpectrum u - energySpectrum u)

/-- The spectral set of a scale-free Hamiltonian, up to an additive constant. -/
def ScaleFree (u : ℝ → E ≃ₗᵢ[ℂ] E) : Prop :=
  energySpectrum u = Set.univ ∨ ∃ c : ℝ, energySpectrum u = Set.Ici c

theorem ScaleFree.differences {u : ℝ → E ≃ₗᵢ[ℂ] E} (h : ScaleFree u) :
    DenseDifferences u := by
  have key : energySpectrum u - energySpectrum u = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases h with h | ⟨c,h⟩
    · rw [h]; exact ⟨x, trivial, 0, trivial, sub_zero x⟩
    · rw [h]
      refine ⟨c + max x 0, ?_, c + max (-x) 0, ?_, ?_⟩
      · exact Set.mem_Ici.mpr (le_add_of_nonneg_right (le_max_right x 0))
      · exact Set.mem_Ici.mpr (le_add_of_nonneg_right (le_max_right (-x) 0))
      · change c + max x 0 - (c + max (-x) 0) = x
        rcases le_total x 0 with hx | hx
        · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
  unfold DenseDifferences
  rw [key]
  exact dense_univ

namespace QuasiFree
variable {m : Modes E α words} (q : QuasiFree g m ν)
include q

/-- The two-norm of `a*(f) a(h)`. -/
theorem packet_norm (f h : E) :
    let x := m.word 1 (fun _ => f) (fun _ => h)
    g.τ (star x * x) = ((ν*(1-ν)*‖f‖^2*‖h‖^2 + ν^2*‖⟪f,h⟫_ℂ‖^2 : ℝ) : ℂ) := by
  intro x
  have e : ⟪f,h⟫_ℂ * ⟪h,f⟫_ℂ = ((‖⟪f,h⟫_ℂ‖^2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm h f, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change g.τ (star (m.word 1 _ _) * m.word 1 _ _) = _
  rw [q.adj, q.wick, ← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 1) (n := 1)).symm,
    Matrix.det_fin_two]
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
  simp only [Matrix.submatrix_apply, h0, h1, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, two, Matrix.of_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.coe_algebraMap] at e ⊢
  linear_combination (ν : ℂ)^2 * e

theorem packet_ne_zero (hν : ν ∈ Set.Ioo (0 : ℝ) 1) {f h : E} (hf : f ≠ 0) (hh : h ≠ 0) :
    m.word 1 (fun _ => f) (fun _ => h) ≠ 0 := by
  intro z
  have e := q.packet_norm f h
  simp only [z, mul_zero] at e
  have t : g.τ 0 = 0 := by simpa using (g.ip 0 0).symm
  rw [t] at e
  have e' := Complex.ofReal_injective (e.symm.trans Complex.ofReal_zero.symm)
  have a : 0 < ν*(1-ν)*‖f‖^2*‖h‖^2 := by
    have := hν.1
    have := sub_pos.mpr hν.2
    have := norm_pos_iff.mpr hf
    have := norm_pos_iff.mpr hh
    positivity
  have b : 0 ≤ ν^2*‖⟪f,h⟫_ℂ‖^2 := by positivity
  linarith

private theorem wick_phase {n k : ℕ} (f h : Fin n → E) (p r : Fin k → E) {a b : ℂ}
    (ha : star a * a = 1) (hb : star b * b = 1) :
    g.τ (m.word n (a • f) (a • h) * m.word k (b • p) (b • r)) =
      g.τ (m.word n f h * m.word k p r) := by
  rw [q.wick, q.wick]
  have e : fromBlocks (two ν (a • h) (a • f)) (two (ν-1 : ℂ) (a • h) (b • p))
      (two ν (b • r) (a • f)) (two ν (b • r) (b • p)) =
      Matrix.diagonal (Sum.elim (fun _ => star a) (fun _ => star b)) *
        fromBlocks (two ν h f) (two (ν-1 : ℂ) h p) (two ν r f) (two ν r p) *
        Matrix.diagonal (Sum.elim (fun _ => a) (fun _ => b)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [two, Matrix.mul_diagonal, Matrix.diagonal_mul, inner_smul_left, inner_smul_right] <;>
      ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have ha' : (star a)^n * a^n = 1 := by rw [← mul_pow, ha, one_pow]
  have hb' : (star b)^k * b^k = 1 := by rw [← mul_pow, hb, one_pow]
  linear_combination ((fromBlocks (two ν h f) (two (ν-1 : ℂ) h p) (two ν r f)
    (two ν r p)).det) * ((star b)^k * b^k * ha' + hb')

/-- Gauge transformations act trivially on the charge-zero words. -/
theorem gauge (n : ℕ) (f h : Fin n → E) {z : ℂ} (hz : star z * z = 1) :
    m.word n (z • f) (z • h) = m.word n f h := by
  have o : star (1 : ℂ) * 1 = 1 := by simp
  have w := fun {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) =>
    q.wick_phase h f f h ha hb
  have aa := w hz hz
  have ab := w hz o
  have ba := w o hz
  simp only [one_smul] at ab ba
  apply g.inj
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
    inner_sub_right, g.ip, g.ip, g.ip, g.ip, q.adj, q.adj, aa, ab, ba]
  ring

/-- Replacing `h` by `h + c` does not change the action on the
gauge-invariant algebra. -/
theorem constant_shift (c t : ℝ) (n : ℕ) (f h : Fin n → E) :
    m.word n (fun i => Complex.exp ((t*c : ℝ) * Complex.I) • m.time t (f i))
      (fun i => Complex.exp ((t*c : ℝ) * Complex.I) • m.time t (h i)) = α t (m.word n f h) := by
  rw [m.evolve]
  apply q.gauge
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp
end QuasiFree

/-- Two facts on the Arveson spectrum: it is closed, and a nonzero
element of a spectral subspace forces the subspace to meet the spectrum.
The second is stated for the operators `a*(f) a(h)`, whose frequencies
are the differences of the energies of `f` and `h`. -/
structure SpectralSubspaces (m : Modes E α words) (S : SpectralTheory α) : Prop where
  closed : IsClosed (S.sp α)
  packet : ∀ f h : E, ∀ a b δ : ℝ,
    SupportedIn m.time f (Set.Icc (a-δ) (a+δ)) → SupportedIn m.time h (Set.Icc (b-δ) (b+δ)) →
    m.word 1 (fun _ => f) (fun _ => h) ≠ 0 → ∃ ω ∈ S.sp α, |a-b-ω| ≤ 2*δ

namespace SpectralSubspaces
variable {m : Modes E α words} {S : SpectralTheory α} (B : SpectralSubspaces m S)
include B

theorem differences (q : QuasiFree g m ν) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    energySpectrum m.time - energySpectrum m.time ⊆ S.sp α := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  rw [← B.closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f,hf,sf⟩ := ha (ε/4) (by positivity)
  obtain ⟨h,hh,sh⟩ := hb (ε/4) (by positivity)
  obtain ⟨ω,hω,close⟩ := B.packet f h a b (ε/4) sf sh (q.packet_ne_zero hν hf hh)
  exact ⟨ω,hω,by rw [Real.dist_eq]; linarith⟩

/-- `Sp(α) = ℝ`, from the density of the energy differences alone. -/
theorem full (q : QuasiFree g m ν) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (dense : DenseDifferences m.time) : S.sp α = Set.univ := by
  rw [← B.closed.closure_eq]
  exact (dense.mono (B.differences q hν)).closure_eq
end SpectralSubspaces
end
end EmergentSpaceTime
