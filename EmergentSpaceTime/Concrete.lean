import EmergentSpaceTime.Paper
import EmergentSpaceTime.Kinematics

/-!
The conditional theorems `time_evolution` and `paper`, specialized to the concrete von
Neumann algebra of `Kinematics.lean`. The kinematical inputs `ι`, `embed`,
`trace` and `dense` are no longer hypotheses.
-/
namespace EmergentSpaceTime
open Filter Topology Representation
noncomputable section

variable {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)

/-- The GNS von Neumann algebra of `τ_ν`, with the weak operator topology. -/
def Rν (hν : ν ∈ Set.Ioo (0 : ℝ) 1) : Type := Operators (stateLim hν)

instance : Ring (Rν hν) := inferInstanceAs (Ring (Operators (stateLim hν)))
instance : StarRing (Rν hν) := inferInstanceAs (StarRing (Operators (stateLim hν)))
instance : Algebra ℂ (Rν hν) := inferInstanceAs (Algebra ℂ (Operators (stateLim hν)))
instance : TopologicalSpace (Rν hν) := wot (stateLim hν)
instance : T2Space (Rν hν) := wot_t2 (stateLim hν)
instance : IsTopologicalAddGroup (Rν hν) := wot_addGroup (stateLim hν)
instance : ContinuousSMul ℂ (Rν hν) := wot_smul (stateLim hν)

/-- The tracial GNS data on `Rν`. -/
def gν : GNS (Rν hν) (stateLim hν).GNS := kinGNS hν

instance : Nontrivial (Rν hν) := ⟨⟨0, 1, fun h => by
  have e := congrArg (gν hν).τ h
  rw [(gν hν).normed] at e
  have z : (gν hν).τ 0 = 0 := by
    change τ (stateLim hν) 0 = 0
    rw [← tauL_apply, map_zero]
  exact zero_ne_one (z.symm.trans e)⟩⟩

def ιν (d : ℕ) : Blocks d →⋆ₐ[ℂ] Rν hν := stageHom hν d

theorem ιν_embed (d : ℕ) (a : Blocks d) : ιν hν (d+1) (pascal d a) = ιν hν d a :=
  stage_step hν d a
theorem ιν_trace (d : ℕ) (a : Blocks d) : (gν hν).τ (ιν hν d a) = state ν a :=
  stage_trace hν d a
theorem ιν_dense : Dense (⋃ d, Set.range (ιν hν d)) := stage_dense hν

variable {E I K N M C L : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [Ring N] [StarRing N] [Algebra ℂ N]
  [Ring M] [StarRing M] [Algebra ℂ M]
  [Ring C] [StarRing C] [Algebra ℂ C]
  [Ring L] [StarRing L] [Algebra ℂ L]
  [TopologicalSpace N] [TopologicalSpace M]
  {α : ℝ → Rν hν → Rν hν} {words : Set (Rν hν)}

/-- The time evolution and the first crossed product on the concrete
algebra `Rν`. No scale invariance is assumed. -/
theorem time_evolution_concrete
    (m : Modes E α words) (q : QuasiFree (gν hν) m ν) (ac : AC m.time)
    (differences : DenseDifferences m.time)
    (d : Dynamics (gν hν) α words)
    (S : SpectralTheory α) (sub : SpectralSubspaces m S)
    (P : Crossed (F := d.flow q ac) S N)
    (T : DualTrace P) (trT : TraceTheory T) (X : DualCrossed P L)
    (amenable₁ : Hyperfinite (Rν hν) → Hyperfinite N)
    (n : ℕ → ℕ) (hn : ∀ j, n j ≤ j)
    (limit : Tendsto (fun j => (n j : ℝ) / j) atTop (𝓝 ν)) :
    (∀ k (a : Blocks k), Tendsto
      (fun j => (restrictN j (n j) a).trace / (j.choose (n j) : ℂ))
      atTop (𝓝 ((gν hν).τ (ιν hν k a)))) ∧
    (IIone (Rν hν) ∧ Hyperfinite (Rν hν)) ∧
    (∀ x y, Tendsto (fun t => (gν hν).τ (star x * α t y)) (cocompact ℝ)
      (𝓝 (star ((gν hν).τ x) * (gν hν).τ y))) ∧
    (∀ x, (∀ t, α t x = x) → x = algebraMap ℂ (Rν hν) ((gν hν).τ x)) ∧
    (∀ t : ℝ, t ≠ 0 → ¬ ∃ v : (Rν hν)ˣ, ∀ x, α t x = (v : (Rν hν)) * x * (↑(v⁻¹) : (Rν hν))) ∧
    S.sp α = Set.univ ∧ S.connes = Set.univ ∧
    (IIinf N ∧ Hyperfinite N) ∧ T.τ 1 = ⊤ :=
  time_evolution hν (ιν hν) (ιν_embed hν) (ιν_trace hν) (ιν_dense hν) m q ac differences d S sub P T trT X
    amenable₁ n hn limit

/-- The main conditional theorem on the concrete algebra `Rν`. The
remaining hypotheses concern the dynamics and the crossed products. -/
theorem paper_concrete
    (m : Modes E α words) (q : QuasiFree (gν hν) m ν) (ac : AC m.time)
    (scaleFree : ScaleFree m.time)
    (d : Dynamics (gν hν) α words)
    (S : SpectralTheory α) (sub : SpectralSubspaces m S)
    (P : Crossed (F := d.flow q ac) S N)
    (T : DualTrace P) (trT : TraceTheory T) (X : DualCrossed P L)
    (amenable₁ : Hyperfinite (Rν hν) → Hyperfinite N)
    (lift : Lift I K (d.flow q ac)) (ext : Extension P)
    (A : Core M C) (B : Second T ext lift A) (dual : Duality B)
    (amenable₂ : Hyperfinite N → Hyperfinite M)
    (n : ℕ → ℕ) (hn : ∀ j, n j ≤ j)
    (limit : Tendsto (fun j => (n j : ℝ) / j) atTop (𝓝 ν)) :
    (∀ k (a : Blocks k), Tendsto
      (fun j => (restrictN j (n j) a).trace / (j.choose (n j) : ℂ))
      atTop (𝓝 ((gν hν).τ (ιν hν k a)))) ∧
    (IIone (Rν hν) ∧ Hyperfinite (Rν hν)) ∧
    (∀ x y, Tendsto (fun t => (gν hν).τ (star x * α t y)) (cocompact ℝ)
      (𝓝 (star ((gν hν).τ x) * (gν hν).τ y))) ∧
    (∀ x, (∀ t, α t x = x) → x = algebraMap ℂ (Rν hν) ((gν hν).τ x)) ∧
    (∀ t : ℝ, t ≠ 0 → ¬ ∃ v : (Rν hν)ˣ, ∀ x, α t x = (v : (Rν hν)) * x * (↑(v⁻¹) : (Rν hν))) ∧
    S.sp α = Set.univ ∧ S.connes = Set.univ ∧
    (IIinf N ∧ Hyperfinite N) ∧ T.τ 1 = ⊤ ∧
    (∀ s t x, lift.scale s (α t x) = α (Real.exp (2*s)*t) (lift.scale s x)) ∧
    (ext.θ lift 0 = 1 ∧ ∀ s t, ext.θ lift (s+t) = ext.θ lift s * ext.θ lift t) ∧
    (∀ s x, Positive x → T.τ (ext.θ lift s x) = ENNReal.ofReal (Real.exp (-2*s)) * T.τ x) ∧
    (∀ r, A.σ r = B.dual (-2*r)) ∧
    (IIIone A ∧ Hyperfinite M) :=
  paper hν (ιν hν) (ιν_embed hν) (ιν_trace hν) (ιν_dense hν) m q ac scaleFree d S sub P T trT X
    amenable₁ lift ext A B dual amenable₂ n hn limit

end
end EmergentSpaceTime
