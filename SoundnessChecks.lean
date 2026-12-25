import EmergentSpaceTime
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
Non-degeneracy and soundness regression checks for `EmergentSpaceTime`.
Run with: `lake env lean SoundnessChecks.lean`
-/

open EmergentSpaceTime Filter Topology Matrix
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace SoundnessChecks

local instance : StarRing Unit where
  star _ := ()
  star_involutive _ := rfl
  star_mul _ _ := rfl
  star_add _ _ := rfl

/-- The zero ring `Unit` is not a `Factor`. -/
theorem unit_not_factor : ¬ Factor Unit := by
  rintro ⟨hnt, _⟩
  obtain ⟨x, y, hxy⟩ := hnt
  exact hxy (Subsingleton.elim x y)

/-- The zero ring `Unit` cannot satisfy `IIIone`. -/
theorem unit_not_IIIone (A : Core Unit Unit) : ¬ IIIone A :=
  fun h => unit_not_factor h.1

/-- Stage 1 concrete `Rν hν` is genuinely non-degenerate:
    every level embedding `ιν hν k` is injective, `Rν hν` is noncommutative,
    `τ` is faithful, and the GNS Hilbert space is infinite-dimensional. -/
theorem stage1_kinematics_nondegenerate {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ k, Function.Injective (ιν hν k)) ∧
    (∃ x y : Rν hν, x * y ≠ y * x) ∧
    (∀ x : Rν hν, (gν hν).τ (star x * x) = 0 → x = 0) ∧
    (¬ Module.Finite ℂ (stateLim hν).GNS) := by
  have hinj : ∀ k, Function.Injective (ιν hν k) := fun k =>
    (gν hν).local_inj hν (ιν hν k).toLinearMap (kin_gram hν k)
  have hnoncomm : ∃ x y : Rν hν, x * y ≠ y * x := by
    let a : Blocks 2 := Pi.single 1 (Matrix.single ⟨0, by decide⟩ ⟨1, by decide⟩ 1)
    let b : Blocks 2 := Pi.single 1 (Matrix.single ⟨1, by decide⟩ ⟨0, by decide⟩ 1)
    refine ⟨ιν hν 2 a, ιν hν 2 b, ?_⟩
    intro h
    rw [← map_mul, ← map_mul] at h
    have hab := hinj 2 h
    have e := congrFun (congrFun (congrFun hab 1) ⟨0, by decide⟩) ⟨0, by decide⟩
    simp [a, b] at e
  have hfaith : ∀ x : Rν hν, (gν hν).τ (star x * x) = 0 → x = 0 := by
    intro x hx
    apply (gν hν).inj
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ), (gν hν).ip]
    exact hx
  have hinfH : ¬ Module.Finite ℂ (stateLim hν).GNS := by
    intro hf
    have hfinR : Module.Finite ℂ (Rν hν) :=
      Module.Finite.of_injective (gν hν).J (gν hν).inj
    exact (gν hν).infinite hν (fun d => (ιν hν d).toLinearMap) (kin_gram hν) hfinR
  exact ⟨hinj, hnoncomm, hfaith, hinfH⟩

/-- Under `LocalCAR`, `Lift I K F` cannot degenerate to `I = Empty`, `K = {0}`, or `sign = 0`. -/
theorem lift_nondegenerate {R H I K : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    {g : GNS R H} {F : FreeFlow g} {ν : ℝ}
    (L : LocalCAR F ν) (D : Lift I K F) :
    Nonempty I ∧ Nontrivial K ∧ ∃ i : I, D.sign i ≠ 0 := by
  have hnot_id : ¬ ∀ t x, F.α t x = x := by
    intro h
    obtain ⟨y, hy⟩ := L.nonscalar
    exact hy (F.fixed y fun t => h t y)
  have hsign : ∃ i : I, D.sign i ≠ 0 := by
    by_contra! hz
    apply hnot_id
    intro t x
    have heq : (fun i : I => timeUnitary (K := K) (D.sign i) t) = 1 := by
      funext i
      apply LinearIsometryEquiv.ext
      intro f
      change evolve (D.sign i) t f = f
      apply MeasureTheory.Lp.ext
      filter_upwards [evolve_ae (D.sign i) t f] with y hy
      rw [hy, hz i]
      simp [phase, energy]
    rw [← D.time t x, heq, map_one]
    rfl
  obtain ⟨i0, hi0⟩ := hsign
  have hK : Nontrivial K := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hnot_id
    intro t x
    have heq : (fun i : I => timeUnitary (K := K) (D.sign i) t) = 1 := by
      funext i
      apply LinearIsometryEquiv.ext
      intro f
      apply MeasureTheory.Lp.ext
      exact Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _
    rw [← D.time t x, heq, map_one]
    rfl
  exact ⟨⟨i0⟩, hK, ⟨i0, hi0⟩⟩

/-- Under `Modes`, `Dynamics`, and `LocalCAR`, the one-particle space `E` is infinite-dimensional. -/
theorem modes_E_infinite_dim {R H E : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {α : ℝ → R → R} {words : Set R} {ν : ℝ} {g : GNS R H}
    (m : Modes E α words) (q : QuasiFree g m ν) (ac : AC m.time)
    (d : Dynamics g α words) (L : LocalCAR (d.flow q ac) ν) :
    ¬ FiniteDimensional ℂ E := by
  intro hfinE
  have htop : FiniteDimensional ℂ (⊤ : Submodule ℂ E) := inferInstance
  obtain ⟨ρ, w, hw, _⟩ := m.fock ⊤ htop
  let V : Submodule ℂ H := (LinearMap.range ρ.toLinearMap).map g.J
  haveI : Module.Finite ℂ (Blocks (Module.finrank ℂ (⊤ : Submodule ℂ E))) := finite_blocks _
  let fV : Blocks (Module.finrank ℂ (⊤ : Submodule ℂ E)) →ₗ[ℂ] V :=
    (g.J.comp ρ.toLinearMap).codRestrict V (fun x => ⟨ρ x, ⟨x, rfl⟩, rfl⟩)
  haveI : Module.Finite ℂ V :=
    Module.Finite.of_surjective fV (by rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩)
  have hclosed : IsClosed (V : Set H) := Submodule.closed_of_finiteDimensional V
  have hsub : Submodule.span ℂ (g.J '' words) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, f, h, rfl⟩ := m.cover y hy
    let f' : Fin n → (⊤ : Submodule ℂ E) := fun i => ⟨f i, trivial⟩
    let h' : Fin n → (⊤ : Submodule ℂ E) := fun i => ⟨h i, trivial⟩
    have e := hw n f' h'
    exact ⟨_, ⟨w n f' h', e.symm⟩, rfl⟩
  have htopV : V = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := d.dense x
    exact hclosed.closure_subset_iff.mpr hsub hx
  haveI : Module.Finite ℂ H := Module.Finite.equiv (LinearEquiv.ofTop V htopV)
  exact L.infinite (Module.Finite.of_injective g.J g.inj)

/-- Stage 2 `N` cannot collapse to `Unit`, finite dimension, or `R`, and `P.dual` is nontrivial. -/
theorem stage2_N_nondegenerate {R H N : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Ring N] [StarRing N] [Algebra ℂ N]
    {g : GNS R H} {F : FreeFlow g} {ν : ℝ} {S : SpectralTheory F.α}
    (L : LocalCAR F ν) (P : Crossed S N) :
    Nontrivial N ∧ ¬ Module.Finite ℂ N ∧ ¬ Function.Surjective P.π ∧ ∃ k, P.dual k ≠ 1 := by
  have hinfN : ¬ Module.Finite ℂ N := fun hf =>
    L.infinite (Module.Finite.of_injective P.π.toLinearMap P.faithful)
  have hntN : Nontrivial N := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hinfN inferInstance
  have hnsurj : ¬ Function.Surjective P.π := by
    intro hsurj
    obtain ⟨v0, hv0⟩ := hsurj (P.u 1).val
    obtain ⟨w0, hw0⟩ := hsurj (P.u 1).inv
    have h1 : v0 * w0 = 1 := P.faithful (by rw [map_mul, map_one, hv0, hw0, Units.val_inv])
    have h2 : w0 * v0 = 1 := P.faithful (by rw [map_mul, map_one, hv0, hw0, Units.inv_val])
    let v : Rˣ := ⟨v0, w0, h1, h2⟩
    apply L.outer (t := 1) one_ne_zero
    refine ⟨v, fun x => P.faithful ?_⟩
    have hc := P.cov 1 x
    have e := congrArg (fun b => b * (P.u 1).inv) hc
    simp only [mul_assoc, Units.val_inv, mul_one] at e
    rw [map_mul, map_mul]
    change P.π (F.α 1 x) = P.π v0 * P.π x * P.π w0
    rw [hv0, hw0, e, mul_assoc]
  have hdual : ∃ k, P.dual k ≠ 1 := by
    by_contra! htriv
    apply hnsurj
    intro z
    exact P.fixed z fun k => by rw [htriv k]; rfl
  exact ⟨hntN, hinfN, hnsurj, hdual⟩

/-- Stage 3 `M` and `C` must be nontrivial and infinite-dimensional, `A.u t ≠ 0`,
    and `A.ι : M →⋆ₐ[ℂ] C` cannot be surjective (`C` cannot collapse to `M`). -/
theorem stage3_M_C_nondegenerate
    {R H I K N M C : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    [Ring N] [StarRing N] [Algebra ℂ N]
    [Ring M] [StarRing M] [Algebra ℂ M]
    [Ring C] [StarRing C] [Algebra ℂ C]
    {g : GNS R H} {F : FreeFlow g} {ν : ℝ} {S : SpectralTheory F.α}
    {P : Crossed S N} {T : DualTrace P} {E : Extension P} {D : Lift I K F}
    {A : Core M C} (L : LocalCAR F ν) (B : Second T E D A) :
    Nontrivial M ∧ ¬ Module.Finite ℂ M ∧
    Nontrivial C ∧ ¬ Module.Finite ℂ C ∧
    (∀ t, (A.u t : C) ≠ 0) ∧
    ¬ Function.Surjective A.ι := by
  have hinfM : ¬ Module.Finite ℂ M := fun hf =>
    L.infinite (Module.Finite.of_injective (B.π.comp P.π).toLinearMap (B.faithful.comp P.faithful))
  have hntM : Nontrivial M := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hinfM inferInstance
  have hinfC : ¬ Module.Finite ℂ C := fun hf =>
    hinfM (Module.Finite.of_injective A.ι.toLinearMap A.inj)
  have hntC : Nontrivial C := A.inj.nontrivial
  have hu_ne : ∀ t, (A.u t : C) ≠ 0 := by
    intro t hz
    have h1 : (1 : C) = 0 := by
      calc
        (1 : C) = (A.u t : C) * ↑((A.u t)⁻¹) := (Units.mul_inv (A.u t)).symm
        _ = 0 := by rw [hz, zero_mul]
    exact one_ne_zero h1
  have hnsurj : ¬ Function.Surjective A.ι := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (A.u 1 : C)
    have hfix := (A.dual_fixed (A.u 1 : C)).mpr ⟨x, hx⟩ Real.pi
    have hchar := A.dual_char Real.pi 1
    rw [hfix, mul_one, Complex.exp_pi_mul_I] at hchar
    have hneg : (A.u 1 : C) = -(A.u 1 : C) := by
      simpa using hchar
    have htwo : ((2 : ℂ) • (A.u 1 : C)) = 0 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      conv_lhs => rhs; rw [hneg]
      simp
    have hz : (A.u 1 : C) = 0 := by
      have h := congrArg (fun z : C => ((2 : ℂ)⁻¹) • z) htwo
      simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at h
      exact h
    exact hu_ne 1 hz
  exact ⟨hntM, hinfM, hntC, hinfC, hu_ne, hnsurj⟩

/-- For any nontrivial algebra `A`, the indiscrete topology `⊤` cannot satisfy `Hyperfinite`. -/
theorem hyperfinite_blocks_indiscrete (A : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] [Nontrivial A] :
    ¬ @Hyperfinite A _ _ _ ⊤ := by
  rintro ⟨ht2, _⟩
  have htop_eq : (⊤ : TopologicalSpace A) =
      { IsOpen := fun s => s = ∅ ∨ s = Set.univ
        isOpen_univ := Or.inr rfl
        isOpen_inter := fun s t hs ht => by
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
        isOpen_sUnion := fun S hS => by
          by_cases h : Set.univ ∈ S
          · exact Or.inr (Set.eq_univ_of_forall fun x => ⟨Set.univ, h, trivial⟩)
          · left
            ext x
            simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro t ht
            rcases hS t ht with rfl | rfl
            · exact Set.notMem_empty x
            · exact absurd ht h } := by
    apply le_antisymm
    · intro s hs
      rcases hs with rfl | rfl
      · exact @isOpen_empty A ⊤
      · exact @isOpen_univ A ⊤
    · exact le_top
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  letI : TopologicalSpace A := ⊤
  obtain ⟨u, v, hu, hv, hxu, hyv, hdisj⟩ := ht2.t2 hxy
  have hu' : u = ∅ ∨ u = Set.univ := by
    change (⊤ : TopologicalSpace A).IsOpen u at hu
    rwa [htop_eq] at hu
  have hv' : v = ∅ ∨ v = Set.univ := by
    change (⊤ : TopologicalSpace A).IsOpen v at hv
    rwa [htop_eq] at hv
  rcases hu' with rfl | rfl
  · exact Set.notMem_empty x hxu
  · rcases hv' with rfl | rfl
    · exact Set.notMem_empty y hyv
    · exact (Set.disjoint_left.mp hdisj) (a := x) trivial trivial

/-- Under any topology witnessing `Hyperfinite` on an infinite-dimensional algebra,
    no single finite-dimensional subspace can be dense. -/
theorem hyperfinite_no_dense_finite_stage {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [TopologicalSpace A]
    (hinf : ¬ Module.Finite ℂ A) (hhyp : Hyperfinite A)
    (S : Submodule ℂ A) [Module.Finite ℂ S] :
    ¬ Dense (S : Set A) := by
  obtain ⟨ht2, hadd, hsmul, _⟩ := hhyp
  intro hdense
  have hclosed : IsClosed (S : Set A) := Submodule.closed_of_finiteDimensional S
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hdense x
    rwa [hclosed.closure_eq] at hx
  exact hinf (Module.Finite.equiv (LinearEquiv.ofTop S htop))

/-- Unitary conjugation preserves `Positive`, so `DualTrace.outer` never evaluates `T.τ`
    off the positive cone. -/
theorem unitary_conjugate_preserves_positive {N : Type*} [Ring N] [StarRing N]
    (v : Nˣ) (hv : star (v : N) = ↑(v⁻¹)) {x : N} (hx : Positive x) :
    Positive ((v : N) * x * ↑(v⁻¹)) := by
  obtain ⟨y, rfl⟩ := hx
  rw [← hv]
  refine ⟨y * star (v : N), ?_⟩
  simp only [StarMul.star_mul, star_star, mul_assoc]

section Energies
open MeasureTheory
open scoped Pointwise FourierTransform

/-- A test function whose transform is nonzero at `0` and vanishes outside a
given neighbourhood of `0`. -/
theorem exists_test {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ → ℂ, Integrable k ∧ transform k 0 ≠ 0 ∧ ∀ x, ε ≤ |x| → transform k x = 0 := by
  let r := ε / (2*Real.pi)
  have hr : 0 < r := by positivity
  let b : ContDiffBump (0 : ℝ) := ⟨r/2, r, by positivity, by linarith⟩
  have hs : HasCompactSupport (fun x : ℝ => ((b (-x) : ℝ) : ℂ)) := by
    have := (b.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ))
    exact this.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ((b (-x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_neg)
  let ψ : SchwartzMap ℝ ℂ := hs.toSchwartzMap hd
  let k : SchwartzMap ℝ ℂ := 𝓕⁻ ψ
  have key (x : ℝ) : transform k x = ((b (x/(2*Real.pi)) : ℝ) : ℂ) := by
    have e : 𝓕 (k : ℝ → ℂ) (-(x/(2*Real.pi))) = ψ (-(x/(2*Real.pi))) := by
      rw [← SchwartzMap.fourier_coe]
      simp [k]
    have h : ψ (-(x/(2*Real.pi))) = ((b (x/(2*Real.pi)) : ℝ) : ℂ) := by
      change ((b (- -(x/(2*Real.pi))) : ℝ) : ℂ) = _
      rw [neg_neg]
    rw [← h, ← e, Real.fourier_eq']
    unfold transform
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    congr 3
    push_cast
    field_simp
  refine ⟨k, k.integrable, ?_, ?_⟩
  · rw [key, zero_div, b.one_of_mem_closedBall (by simp; positivity)]
    simp
  · intro x hx
    rw [key, b.zero_of_le_dist, Complex.ofReal_zero]
    change r ≤ dist (x/(2*Real.pi)) 0
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact div_le_div_of_nonneg_right hx (by positivity)

/-- For a trivial time evolution the spectrum is contained in `{0}`. -/
theorem trivial_spectrum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    energySpectrum (fun _ : ℝ => LinearIsometryEquiv.refl ℂ E) ⊆ {0} := by
  intro x hx
  by_contra h0
  change x ≠ 0 at h0
  have hp := abs_pos.mpr h0
  obtain ⟨f,hf,hs⟩ := hx (|x|/2) (by positivity)
  obtain ⟨k,hk,k0,hv⟩ := exists_test (show 0 < |x|/2 by positivity)
  have e := hs k hk (fun y hy => hv y ?_) f
  · simp only [LinearIsometryEquiv.coe_refl, id_eq] at e
    rw [integral_mul_const] at e
    have t : transform k 0 = ∫ t : ℝ, k t := by simp [transform]
    rw [← t] at e
    exact (mul_ne_zero k0 (inner_self_ne_zero.mpr hf)) e
  · have a := abs_sub_abs_le_abs_sub x y
    have b : |x-y| ≤ |x|/2 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    linarith

/-- A trivial time evolution violates the assumption of Section 4. -/
theorem trivial_not_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ¬ DenseDifferences (fun _ : ℝ => LinearIsometryEquiv.refl ℂ E) := by
  intro h
  have s : energySpectrum (fun _ : ℝ => LinearIsometryEquiv.refl ℂ E) -
      energySpectrum (fun _ : ℝ => LinearIsometryEquiv.refl ℂ E) ⊆ {0} := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    have a0 : a = 0 := trivial_spectrum ha
    have b0 : b = 0 := trivial_spectrum hb
    simp [a0,b0]
  have c := (h.mono s).closure_eq
  rw [closure_singleton] at c
  exact one_ne_zero (show (1 : ℝ) ∈ ({0} : Set ℝ) by rw [c]; trivial)

/-- Every positive energy lies in the spectrum of the multiplication
operator `exp y` on `L²(ℝ, dy)`, the positive-energy half of a scale-free
Hamiltonian in logarithmic coordinates. -/
theorem positive_energies :
    Set.Ici (0 : ℝ) ⊆ energySpectrum (fun t => timeUnitary (K := ℂ) 1 t) := by
  intro x hx δ hδ
  change 0 ≤ x at hx
  let a := Real.log (x + δ/2)
  let b := Real.log (x + δ)
  have hab : a < b := Real.log_lt_log (by positivity) (by linarith)
  let f : Waves ℂ := indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b)) (by simp) (1 : ℂ)
  refine ⟨f, ?_, ?_⟩
  · intro h
    have n := congrArg norm h
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_zero] at n
    simp only [norm_one, one_mul, Measure.real, Real.volume_Icc] at n
    rw [ENNReal.toReal_ofReal (by linarith)] at n
    exact (Real.rpow_pos_of_pos (sub_pos.mpr hab) _).ne' n
  · intro k hk hz p
    have hi := L2.integrable_inner (𝕜 := ℂ) p f
    let G : ℝ × ℝ → ℂ := fun z => k z.1 * (phase 1 z.1 z.2 * ⟪p z.2, f z.2⟫_ℂ)
    have hG : Integrable G (volume.prod volume) := by
      have base := hk.mul_prod hi
      have c : Continuous (fun z : ℝ × ℝ => phase 1 z.1 z.2) := by
        unfold phase energy; fun_prop
      have := base.bdd_mul c.aestronglyMeasurable (c := 1)
        (Eventually.of_forall fun z => by simp [phase, Complex.norm_exp])
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [G]; ring
    calc
      ∫ t : ℝ, k t * ⟪p, timeUnitary (K := ℂ) 1 t f⟫_ℂ
          = ∫ t : ℝ, ∫ y : ℝ, G (t,y) := by
            apply integral_congr_ae
            apply Eventually.of_forall
            intro t
            change k t * ⟪p, evolve 1 t f⟫_ℂ = _
            rw [L2.inner_def, ← integral_const_mul]
            apply integral_congr_ae
            filter_upwards [evolve_ae 1 t f] with y hy
            simp only [G, hy, inner_smul_right]
      _ = ∫ y : ℝ, ∫ t : ℝ, G (t,y) := integral_integral_swap hG
      _ = ∫ y : ℝ, (0 : ℂ) := by
            apply integral_congr_ae
            have hf : (f : ℝ → ℂ) =ᵐ[volume] (Set.Icc a b).indicator fun _ => (1 : ℂ) :=
              indicatorConstLp_coeFn
            filter_upwards [hf] with y hy
            by_cases m : y ∈ Set.Icc a b
            · have e : ∀ t, G (t,y) = k t * Complex.exp ((t * Real.exp y : ℝ) * Complex.I) *
                  ⟪p y, f y⟫_ℂ := by
                intro t; simp only [G, phase, energy, one_mul]; ring
              simp only [e]
              rw [integral_mul_const]
              change transform k (Real.exp y) * _ = 0
              rw [hz, zero_mul]
              have l := (Real.log_le_iff_le_exp (by positivity)).mp m.1
              have u := (Real.le_log_iff_exp_le (by positivity)).mp m.2
              exact ⟨by linarith, u⟩
            · have z : f y = 0 := by rw [hy, Set.indicator_of_notMem m]
              simp [G, z]
      _ = 0 := by simp

/-- The assumption of Section 4 holds for that operator. -/
theorem half_line_dense : DenseDifferences (fun t => timeUnitary (K := ℂ) 1 t) := by
  have key : energySpectrum (fun t => timeUnitary (K := ℂ) 1 t) -
      energySpectrum (fun t => timeUnitary (K := ℂ) 1 t) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine ⟨max x 0, positive_energies (Set.mem_Ici.mpr (le_max_right x 0)), max (-x) 0,
      positive_energies (Set.mem_Ici.mpr (le_max_right (-x) 0)), ?_⟩
    change max x 0 - max (-x) 0 = x
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  unfold DenseDifferences
  rw [key]
  exact dense_univ
end Energies

end SoundnessChecks
end
