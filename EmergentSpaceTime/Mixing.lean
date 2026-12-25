import EmergentSpaceTime.Base
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.Instances.Matrix

namespace EmergentSpaceTime
open Topology Filter Matrix
open scoped InnerProductSpace
noncomputable section

/-- The sign and 2π are absorbed into the density by the spectral change
of variable. This representation is the absolutely continuous spectral
theorem applied to a two-point function. -/
def fourier (f : ℝ → ℂ) (t : ℝ) := ∫ v : ℝ, Real.fourierChar (-(v*t)) • f v

/-- Wick determinant for a pair of charge-zero words. Off-diagonal
blocks are contractions between different words. No decay is assumed. -/
def Wick (c : ℝ → ℂ) (a b : ℂ) : Prop :=
  ∃ m n : ℕ, ∃ A : Matrix (Fin m) (Fin m) ℂ, ∃ D : Matrix (Fin n) (Fin n) ℂ,
    ∃ F : Fin m → Fin n → ℝ → ℂ, ∃ G : Fin n → Fin m → ℝ → ℂ,
    A.det = a ∧ D.det = b ∧ ∀ t, c t =
      (fromBlocks A (Matrix.of fun i j => fourier (F i j) t)
        (Matrix.of fun i j => fourier (G i j) t) D).det

theorem wick_limit {c : ℝ → ℂ} {a b : ℂ} (h : Wick c a b) :
    Tendsto c (cocompact ℝ) (𝓝 (a*b)) := by
  obtain ⟨m,n,A,D,F,G,rfl,rfl,hc⟩ := h
  let B := fun t => fromBlocks A (Matrix.of fun i j => fourier (F i j) t)
        (Matrix.of fun i j => fourier (G i j) t) D
  have lim : Tendsto B (cocompact ℝ) (𝓝 (fromBlocks A 0 0 D)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    cases i <;> cases j
    · exact tendsto_const_nhds
    · exact Real.tendsto_integral_exp_smul_cocompact _
    · exact Real.tendsto_integral_exp_smul_cocompact _
    · exact tendsto_const_nhds
  have hd : Continuous (fun X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ => X.det) :=
    continuous_id.matrix_det
  have he := (hd.tendsto _).comp lim
  simp only [det_fromBlocks_zero₂₁] at he
  exact he.congr' (Eventually.of_forall fun t => (hc t).symm)

variable {H : Type*} [NormedAddCommGroup H]

/-- Uniformity in time lets one take the dense-set limit after the time limit. -/
private theorem extend_limit (S : Set H) (dense : Dense S) (f : H → ℝ → ℂ)
    (g : H → ℂ) (cont : Continuous g)
    (K : ℝ) (hk : 0 ≤ K)
    (bound : ∀ x y t, ‖f x t - f y t‖ ≤ ‖x-y‖ * K)
    (lim : ∀ x ∈ S, Tendsto (f x) (cocompact ℝ) (𝓝 (g x))) (x : H) :
    Tendsto (f x) (cocompact ℝ) (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨δ,hd,hg⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := x)) _ hp
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (dense x) (min δ (ε/3/(K+1)))
    (by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hxy
  have h3 := hg (show dist y x < δ by rwa [dist_comm])
  have h4 := (lt_div_iff₀ (by positivity : 0 < K+1)).mp h2
  filter_upwards [Metric.tendsto_nhds.mp (lim y hy) _ hp] with t ht
  have h5 := bound x y t
  rw [← dist_eq_norm, ← dist_eq_norm] at h5
  linarith [dist_nonneg (x := x) (y := y), dist_triangle (f x t) (f y t) (g x),
    dist_triangle (f y t) (g y) (g x)]

variable [InnerProductSpace ℂ H]
def Mixing (U : ℝ → H ≃ₗᵢ[ℂ] H) (Ω x y : H) :=
  Tendsto (fun t => ⟪x, U t y⟫_ℂ) (cocompact ℝ) (𝓝 (⟪x, Ω⟫_ℂ * ⟪Ω, y⟫_ℂ))

theorem mixing (U : ℝ → H ≃ₗᵢ[ℂ] H) (Ω : H) (words : Set H)
    (dense : Dense (Submodule.span ℂ words : Set H))
    (wick : ∀ x ∈ words, ∀ y ∈ words,
      Wick (fun t => ⟪x, U t y⟫_ℂ) ⟪x, Ω⟫_ℂ ⟪Ω, y⟫_ℂ) (x y : H) :
    Mixing U Ω x y := by
  have poly : ∀ a ∈ Submodule.span ℂ words, ∀ b ∈ Submodule.span ℂ words,
      Mixing U Ω a b := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb => exact wick_limit (wick a ha b hb)
      | zero => simp [Mixing]
      | add b c _ _ hb hc =>
        unfold Mixing at *
        simp only [map_add, inner_add_right, mul_add]
        exact hb.add hc
      | smul k b _ hb =>
        unfold Mixing at *
        simp only [map_smul, inner_smul_right, mul_left_comm ⟪a, Ω⟫_ℂ k]
        exact hb.const_mul k
    | zero => intro b _; simp [Mixing]
    | add a b _ _ ha hb =>
      intro c hc
      unfold Mixing
      simp only [inner_add_left, add_mul]
      exact (show Tendsto _ _ _ from ha c hc).add (hb c hc)
    | smul k a _ ha =>
      intro b hb
      unfold Mixing
      simp only [inner_smul_left, mul_assoc]
      exact (show Tendsto _ _ _ from ha b hb).const_mul _
  have left : ∀ b ∈ Submodule.span ℂ words, Mixing U Ω x b := by
    intro b hb
    refine extend_limit _ dense (fun a t => ⟪a, U t b⟫_ℂ)
      (fun a => ⟪a, Ω⟫_ℂ * ⟪Ω, b⟫_ℂ) (by fun_prop) ‖b‖ (norm_nonneg _) ?_
      (fun a ha => poly a ha b hb) x
    intro a c t
    rw [← inner_sub_left]
    simpa using norm_inner_le_norm (𝕜 := ℂ) (a-c) (U t b)
  refine extend_limit _ dense (fun b t => ⟪x, U t b⟫_ℂ)
    (fun b => ⟪x, Ω⟫_ℂ * ⟪Ω, b⟫_ℂ) (by fun_prop) ‖x‖ (norm_nonneg _) ?_ left y
  intro a c t
  rw [← inner_sub_right, ← map_sub, mul_comm]
  simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) x (U t (a-c))
end
end EmergentSpaceTime
