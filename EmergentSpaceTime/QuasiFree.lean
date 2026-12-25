import EmergentSpaceTime.Modes
import EmergentSpaceTime.State

namespace EmergentSpaceTime
open Matrix MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
variable {R H E : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {α : ℝ → R → R} {words : Set R} {ν : ℝ} {g : GNS R H}

def two {m n : ℕ} (c : ℂ) (h : Fin m → E) (f : Fin n → E) :
    Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => c * ⟪h i,f j⟫_ℂ

/-- The finite Wick theorem for the gauge-invariant quasi-free state,
in normal order and for two consecutive balanced strings. The top right
block has coefficient ν-1 because the annihilator comes first. -/
structure QuasiFree (g : GNS R H) (m : Modes E α words) (ν : ℝ) : Prop where
  adj : ∀ n f h, star (m.word n f h) = m.word n h f
  normal : ∀ n f h, g.τ (m.word n f h) = (two ν h f).det
  wick : ∀ n f h k p q, g.τ (m.word n f h * m.word k p q) =
    (fromBlocks (two ν h f) (two (ν-1 : ℂ) h p)
      (two ν q f) (two ν q p)).det

/-- Spectral theorem with absolutely continuous scalar measures,
written in Fourier convention in the two orientations. -/
structure AC (u : ℝ → E ≃ₗᵢ[ℂ] E) where
  pos : E → E → ℝ → ℂ
  neg : E → E → ℝ → ℂ
  right : ∀ f h t, ⟪f, u t h⟫_ℂ = fourier (pos f h) t
  left : ∀ f h t, ⟪u t f, h⟫_ℂ = fourier (neg f h) t

private theorem fourier_scale (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    fourier (fun v => c * f v) t = c * fourier f t := by
  unfold fourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  simp only [mul_smul_comm]

namespace QuasiFree
variable {m : Modes E α words} (q : QuasiFree g m ν)
include q
theorem invariant (u : E ≃ₗᵢ[ℂ] E) (n : ℕ) (f h : Fin n → E) :
    g.τ (m.word n (u ∘ f) (u ∘ h)) = g.τ (m.word n f h) := by
  rw [q.normal,q.normal]
  simp [two]

theorem npoint (n : ℕ) (f h : Fin n → E) :
    g.τ (m.word n f h) = (ν : ℂ)^n * (Matrix.of fun i j => ⟪h i,f j⟫_ℂ).det := by
  rw [q.normal, show two ν h f = (ν : ℂ) • Matrix.of (fun i j => ⟪h i,f j⟫_ℂ) by
    ext i j; rfl, Matrix.det_smul, Fintype.card_fin]

theorem spectral_wick (ac : AC m.time) :
    ∀ x ∈ words, ∀ y ∈ words,
      Wick (fun t => g.τ (star x * α t y)) (star (g.τ x)) (g.τ y) := by
  intro x hx y hy
  obtain ⟨n,f,h,rfl⟩ := m.cover x hx
  obtain ⟨k,p,r,rfl⟩ := m.cover y hy
  refine ⟨n,k,two ν f h,two ν r p,
    (fun i j v => (ν-1 : ℂ) * ac.pos (f i) (p j) v),
    (fun i j v => (ν : ℂ) * ac.neg (r i) (h j) v),?_,(q.normal k p r).symm,?_⟩
  · rw [← g.right, g.ip, mul_one, q.adj, q.normal]
  intro t
  simp only [q.adj,m.evolve,q.wick]
  simp only [two, Function.comp_def, LinearIsometryEquiv.inner_map_map]
  simp only [ac.right, ac.left, fourier_scale]
end QuasiFree

/-- The GNS implementers and density are general GNS inputs. -/
structure Dynamics (g : GNS R H) (α : ℝ → R → R) (words : Set R) where
  zero : ∀ x, α 0 x = x
  add : ∀ s t x, α (s+t) x = α s (α t x)
  U : ℝ → H ≃ₗᵢ[ℂ] H
  implements : ∀ t x, U t (g.J x) = g.J (α t x)
  dense : Dense (Submodule.span ℂ (g.J '' words) : Set H)

def Dynamics.flow (d : Dynamics g α words) {m : Modes E α words}
    (q : QuasiFree g m ν) (ac : AC m.time) : FreeFlow g :=
  ⟨α,d.zero,d.add,d.U,d.implements,words,d.dense,q.spectral_wick ac⟩

def Dynamics.localCAR (d : Dynamics g α words) {m : Modes E α words}
    (q : QuasiFree g m ν) (ac : AC m.time) (hν : ν ∈ Set.Ioo (0 : ℝ) 1)
    (ι : ∀ d, Blocks d →⋆ₐ[ℂ] R) (trace : ∀ d a, g.τ (ι d a) = state ν a) :
    LocalCAR (d.flow q ac) ν :=
  ⟨hν,ι,trace,m.localize⟩
end
end EmergentSpaceTime
