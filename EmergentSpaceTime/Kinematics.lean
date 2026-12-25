import EmergentSpaceTime.Model
import EmergentSpaceTime.Bicommutant
import EmergentSpaceTime.Types

/-!
Unconditional kinematics. The tracial state `τ_ν` on the Pascal tower is
realized on a concrete C*-algebra, and its GNS von Neumann algebra is a
hyperfinite type II₁ factor. No hypothesis on dynamics or on crossed
products enters.
-/
namespace EmergentSpaceTime
open Filter Topology Representation
open scoped ComplexOrder InnerProductSpace
noncomputable section

/-- The model C*-algebra as a type of its own, so that instance search
does not pass through the subalgebra structure. -/
def LimAlg : Type := ↥Lim
instance : CStarAlgebra LimAlg := inferInstanceAs (CStarAlgebra ↥Lim)
instance : PartialOrder LimAlg := CStarAlgebra.spectralOrder LimAlg
instance : StarOrderedRing LimAlg := CStarAlgebra.spectralOrderedRing LimAlg

namespace LimAlg
def val (x : LimAlg) : Seq := Subtype.val x
def mk (x : Seq) (h : x ∈ Lim) : LimAlg := ⟨x,h⟩
theorem ext {x y : LimAlg} (h : x.val = y.val) : x = y := Subtype.ext h
theorem property (x : LimAlg) : x.val ∈ Lim := Subtype.property x
theorem val_mk (x : Seq) (h : x ∈ Lim) : (mk x h).val = x := rfl
theorem val_mul (x y : LimAlg) : (x*y).val = x.val * y.val := rfl
theorem val_add (x y : LimAlg) : (x+y).val = x.val + y.val := rfl
theorem val_sub (x y : LimAlg) : (x-y).val = x.val - y.val := rfl
theorem val_smul (c : ℂ) (x : LimAlg) : (c • x).val = c • x.val := rfl
theorem val_star (x : LimAlg) : (star x).val = star x.val := rfl
theorem val_one : (1 : LimAlg).val = 1 := rfl
theorem val_zero : (0 : LimAlg).val = 0 := rfl
theorem dist_val (x y : LimAlg) : dist x y = dist x.val y.val := rfl
def valL : LimAlg →ₗ[ℂ] Seq where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end LimAlg

theorem seq_mul (k : ℕ) (a b : Blocks k) : seq k (a*b) = seq k a * seq k b := by
  apply Subtype.ext
  funext i
  change lift k i.1 (a*b) i.2 = lift k i.1 a i.2 * lift k i.1 b i.2
  rw [map_mul]
  rfl
theorem seq_add (k : ℕ) (a b : Blocks k) : seq k (a+b) = seq k a + seq k b := by
  apply Subtype.ext
  funext i
  change lift k i.1 (a+b) i.2 = lift k i.1 a i.2 + lift k i.1 b i.2
  rw [map_add]
  rfl
theorem seq_smul (k : ℕ) (c : ℂ) (a : Blocks k) : seq k (c • a) = c • seq k a := by
  apply Subtype.ext
  funext i
  change lift k i.1 (c • a) i.2 = c • lift k i.1 a i.2
  rw [map_smul]
  rfl
theorem seq_star (k : ℕ) (a : Blocks k) : seq k (star a) = star (seq k a) := by
  apply Subtype.ext
  funext i
  change lift k i.1 (star a) i.2 = star (lift k i.1 a i.2)
  rw [map_star]
  rfl

/-- The vacuum functional as a linear map. -/
def tauL {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) :
    Operators φ →ₗ[ℂ] ℂ := (innerₛₗ ℂ (Ω φ)).comp (vec φ)
theorem tauL_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (x : Operators φ) : tauL φ x = τ φ x := rfl

/-- The element of the model algebra generated at level `k`. -/
def stage (k : ℕ) (a : Blocks k) : LimAlg :=
  LimAlg.mk (seq k a) (coh.le_topologicalClosure (seq_mem k a))

theorem coh_dense : Dense {s : LimAlg | s.val ∈ coh} := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hx : x.val ∈ closure (coh : Set Seq) := by
    rw [← lim_closure]
    exact x.property
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨LimAlg.mk y (coh.le_topologicalClosure hy),hy,hd⟩

section State
variable {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1)

theorem icc (hν : ν ∈ Set.Ioo (0 : ℝ) 1) : ν ∈ Set.Icc (0 : ℝ) 1 := ⟨hν.1.le,hν.2.le⟩

/-- The limit state on the model algebra. -/
def stateLim : LimAlg →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ((limL (icc hν)).comp LimAlg.valL) fun x hx => by
    obtain ⟨y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    exact lim_nonneg (icc hν) y.val

theorem stateLim_apply (x : LimAlg) : stateLim hν x = lim (icc hν) x.val := rfl

theorem stateLim_one : stateLim hν 1 = 1 := by
  rw [stateLim_apply]
  exact lim_of_eventually (icc hν) 0 fun d _ => by
    rw [LimAlg.val_one, row_one, state_one]

theorem stateLim_tr (x y : LimAlg) : stateLim hν (x*y) = stateLim hν (y*x) :=
  lim_cyclic (icc hν) x.val y.val

theorem stateLim_null (w : LimAlg) (k : ℕ) (hw : ∀ d, k ≤ d → row d w.val = 0) :
    stateLim hν (star w * w) = 0 := by
  rw [stateLim_apply]
  exact lim_of_eventually (icc hν) k fun d hd => by
    rw [LimAlg.val_mul, row_mul, hw d hd, mul_zero]
    simp [state]

/-- Sequences which vanish eventually are represented by zero. -/
theorem pi_null (z : LimAlg) (k : ℕ) (hz : ∀ d, k ≤ d → row d z.val = 0) :
    π (stateLim hν) z = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change (stateLim hν).gnsStarAlgHom z v = 0
  refine (cyclic (stateLim hν)).induction_on v
    (isClosed_eq ((stateLim hν).gnsStarAlgHom z).continuous continuous_const) ?_
  intro y
  change vec (stateLim hν) (π (stateLim hν) z * π (stateLim hν) y) = 0
  rw [← map_mul, ← inner_self_eq_zero (𝕜 := ℂ), ip, ← map_star, ← map_mul, law]
  apply stateLim_null hν _ k
  intro d hd
  rw [LimAlg.val_mul, row_mul, hz d hd, zero_mul]

/-- The embedding of level `k` into the von Neumann algebra. -/
def stageHom (k : ℕ) : Blocks k →⋆ₐ[ℂ] Operators (stateLim hν) where
  toFun a := π (stateLim hν) (stage k a)
  map_one' := by
    have h := pi_null hν (stage k 1 - 1) k fun d hd => by
      change row d (seq k 1 - 1) = 0
      rw [row_sub, row_seq, lift_one hd, row_one, sub_self]
    rwa [map_sub, map_one, sub_eq_zero] at h
  map_mul' a b := by
    rw [← map_mul]
    exact congrArg _ (LimAlg.ext (seq_mul k a b))
  map_zero' := by
    have e : stage k 0 = 0 := LimAlg.ext (by simpa using seq_smul k 0 0)
    rw [e, map_zero]
  map_add' a b := by
    rw [← map_add]
    exact congrArg _ (LimAlg.ext (seq_add k a b))
  commutes' c := by
    have h := pi_null hν (stage k 1 - 1) k fun d hd => by
      change row d (seq k 1 - 1) = 0
      rw [row_sub, row_seq, lift_one hd, row_one, sub_self]
    rw [map_sub, map_one, sub_eq_zero] at h
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      show stage k (c • 1) = c • stage k 1 from LimAlg.ext (seq_smul k c 1), map_smul, h]
  map_star' a := by
    rw [← map_star]
    exact congrArg _ (LimAlg.ext (seq_star k a))

theorem stageHom_apply (k : ℕ) (a : Blocks k) :
    stageHom hν k a = π (stateLim hν) (stage k a) := rfl

theorem stage_step (k : ℕ) (a : Blocks k) :
    stageHom hν (k+1) (pascal k a) = stageHom hν k a := by
  have h := pi_null hν (stage (k+1) (pascal k a) - stage k a) (k+1) fun d hd => by
    change row d (seq (k+1) (pascal k a) - seq k a) = 0
    rw [row_sub, row_seq, row_seq, lift_step hd, sub_self]
  rwa [map_sub, sub_eq_zero] at h

theorem stage_trace (k : ℕ) (a : Blocks k) :
    τ (stateLim hν) (stageHom hν k a) = state ν a := by
  rw [stageHom_apply, law]
  exact lim_of_eventually (icc hν) k fun d hd => by
    change state ν (row d (seq k a)) = _
    rw [row_seq, lift_state hd]

/-- Coherent sequences are represented by finite-level elements. -/
theorem pi_coh (s : LimAlg) (hs : s.val ∈ coh) :
    ∃ k a, stageHom hν k a = π (stateLim hν) s := by
  obtain ⟨k,hk⟩ := hs
  refine ⟨k, row k s.val, ?_⟩
  have rows : ∀ d, k ≤ d → row d s.val = lift k d (row k s.val) := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => rw [lift_self]
    | succ d hd ih => rw [hk d hd, ih, lift_succ hd]
  have h := pi_null hν (stage k (row k s.val) - s) k fun d hd => by
    change row d (seq k (row k s.val) - s.val) = 0
    rw [row_sub, row_seq, rows d hd, sub_self]
  rwa [map_sub, sub_eq_zero] at h

/-- The tracial GNS data on the von Neumann algebra. -/
def kinGNS : GNS (Operators (stateLim hν)) (stateLim hν).GNS :=
  tracialGNS (stateLim hν) (stateLim_one hν) (stateLim_tr hν)

theorem stage_dense :
    @Dense _ (wot (stateLim hν)) (⋃ k, Set.range (stageHom hν k)) := by
  letI := wot (stateLim hν)
  have d := (wot_dense (stateLim hν)).dense_image (pi_continuous (stateLim hν)) coh_dense
  refine d.mono ?_
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨k,a,h⟩ := pi_coh hν s hs
  exact Set.mem_iUnion.mpr ⟨k,a,h⟩

theorem vec_dense :
    Dense {v : (stateLim hν).GNS | ∃ k a, v = vec (stateLim hν) (stageHom hν k a)} := by
  have c : Continuous fun a : LimAlg => (stateLim hν).gnsStarAlgHom a (Ω (stateLim hν)) := by
    have c0 : Continuous fun a : LimAlg => (stateLim hν).gnsStarAlgHom a :=
      AddMonoidHomClass.continuous_of_bound (stateLim hν).gnsStarAlgHom 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le (stateLim hν).gnsStarAlgHom a
    exact (ContinuousLinearMap.apply ℂ _ (Ω (stateLim hν))).continuous.comp c0
  have d := (cyclic (stateLim hν)).dense_image c coh_dense
  refine d.mono ?_
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨k,a,h⟩ := pi_coh hν s hs
  exact ⟨k,a,by rw [h]; rfl⟩

/-- Pairing of a fixed operator with the finite levels. -/
def zfun (z : Operators (stateLim hν)) (d : ℕ) : Blocks d →ₗ[ℂ] ℂ :=
  (tauL (stateLim hν)).comp ((LinearMap.mulLeft ℂ z).comp (stageHom hν d).toLinearMap)

theorem zfun_apply (z : Operators (stateLim hν)) (d : ℕ) (a : Blocks d) :
    zfun hν z d a = τ (stateLim hν) (z * stageHom hν d a) := rfl

theorem kin_cyclic (x y : Operators (stateLim hν)) :
    τ (stateLim hν) (x*y) = τ (stateLim hν) (y*x) := (kinGNS hν).cyclic x y

theorem zfun_tr (z : Operators (stateLim hν)) (hz : ∀ b, z*b = b*z) (d : ℕ) (a b : Blocks d) :
    zfun hν z d (a*b) = zfun hν z d (b*a) := by
  rw [zfun_apply, zfun_apply, map_mul, map_mul, ← mul_assoc, kin_cyclic, ← mul_assoc, ← hz,
    mul_assoc]

theorem zfun_compat (z : Operators (stateLim hν)) (d : ℕ) (a : Blocks d) :
    zfun hν z (d+1) (pascal d a) = zfun hν z d a := by
  rw [zfun_apply, zfun_apply, stage_step]

theorem zfun_bound (z : Operators (stateLim hν)) (d : ℕ) (a : Blocks d) :
    ‖zfun hν z d a‖^2 ≤ ‖vec (stateLim hν) (star z)‖^2 * (state ν (star a * a)).re := by
  have e : zfun hν z d a =
      ⟪vec (stateLim hν) (star z), vec (stateLim hν) (stageHom hν d a)⟫_ℂ := by
    rw [zfun_apply, ip, star_star]
  have n : (state ν (star a * a)).re = ‖vec (stateLim hν) (stageHom hν d a)‖^2 := by
    have h := ip (stateLim hν) (stageHom hν d a) (stageHom hν d a)
    rw [← map_star, ← map_mul, stage_trace, inner_self_eq_norm_sq_to_K] at h
    rw [← h]
    norm_cast
  rw [e, n, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- A central element pairs with the finite levels like a scalar. -/
theorem central_val (z : Operators (stateLim hν)) (hz : ∀ b, z*b = b*z) (d : ℕ) (a : Blocks d) :
    τ (stateLim hν) (z * stageHom hν d a) =
      τ (stateLim hν) z * τ (stateLim hν) (stageHom hν d a) := by
  have h := extremal hν (zfun hν z) (zfun_tr hν z hz) (zfun_compat hν z) _ (zfun_bound hν z) d a
  rw [zfun_apply, zfun_apply] at h
  rw [h, map_one, mul_one, stage_trace]

theorem central_orth (z : Operators (stateLim hν)) (hz : ∀ b, z*b = b*z)
    (y : (stateLim hν).GNS) :
    ⟪vec (stateLim hν) (star z - algebraMap ℂ _ (star (τ (stateLim hν) z))), y⟫_ℂ = 0 := by
  refine closure_minimal (s := {v | ∃ k a, v = vec (stateLim hν) (stageHom hν k a)})
    (t := {y | ⟪vec (stateLim hν) (star z - algebraMap ℂ _ (star (τ (stateLim hν) z))), y⟫_ℂ = 0})
    ?_ (isClosed_eq (continuous_const.inner continuous_id) continuous_const) (vec_dense hν y)
  rintro _ ⟨k,a,rfl⟩
  change ⟪vec (stateLim hν) _, vec (stateLim hν) (stageHom hν k a)⟫_ℂ = 0
  rw [ip]
  have ew : star (star z - algebraMap ℂ _ (star (τ (stateLim hν) z))) * stageHom hν k a =
      z * stageHom hν k a - τ (stateLim hν) z • stageHom hν k a := by
    rw [star_sub, star_star, ← algebraMap_star_comm, star_star, sub_mul,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [ew, ← tauL_apply, map_sub, map_smul, tauL_apply, tauL_apply, central_val hν z hz,
    smul_eq_mul, sub_self]

theorem kin_factor : Factor (Operators (stateLim hν)) := by
  refine ⟨⟨0, 1, fun h => ?_⟩, fun z hz => ?_⟩
  · have e := congrArg (τ (stateLim hν)) h
    rw [tau_one (stateLim hν) (stateLim_one hν), ← tauL_apply, map_zero] at e
    exact zero_ne_one e
  · have wz : star z - algebraMap ℂ _ (star (τ (stateLim hν) z)) = 0 :=
      (separating (stateLim hν) (kin_cyclic hν))
        (((inner_self_eq_zero (𝕜 := ℂ)).mp (central_orth hν z hz _)).trans (map_zero _).symm)
    refine ⟨τ (stateLim hν) z, ?_⟩
    have e2 := congrArg star (sub_eq_zero.mp wz)
    rwa [star_star, ← algebraMap_star_comm, star_star] at e2

theorem kin_gram (d : ℕ) (a : Blocks d) :
    τ (stateLim hν) (star (stageHom hν d a) * stageHom hν d a) = state ν (star a * a) := by
  rw [← map_star, ← map_mul, stage_trace]

/-- Unconditional kinematics: the GNS von Neumann algebra of the limit
trace is a hyperfinite type II₁ factor, and its trace is the large-N limit
of the normalized traces on the fixed particle number sectors. -/
theorem kinematics :
    (∀ k a, stageHom hν (k+1) (pascal k a) = stageHom hν k a) ∧
    (∀ k a, τ (stateLim hν) (stageHom hν k a) = state ν a) ∧
    (∀ x y, τ (stateLim hν) (x*y) = τ (stateLim hν) (y*x)) ∧
    IIone (Operators (stateLim hν)) ∧
    @Hyperfinite (Operators (stateLim hν)) _ _ _ (wot (stateLim hν)) ∧
    (∀ (k : ℕ) (a : Blocks k) (N : ℕ → ℕ), (∀ m, N m ≤ m) →
      Tendsto (fun m => (N m : ℝ) / m) atTop (𝓝 ν) →
      Tendsto (fun m => (restrictN m (N m) a).trace / (m.choose (N m) : ℂ)) atTop
        (𝓝 (τ (stateLim hν) (stageHom hν k a)))) := by
  refine ⟨stage_step hν, stage_trace hν, (kinGNS hν).cyclic, ?_, ?_, ?_⟩
  · exact ⟨kin_factor hν, (kinGNS hν).finiteUnit,
      (kinGNS hν).infinite hν (fun d => (stageHom hν d).toLinearMap) (kin_gram hν)⟩
  · refine ⟨wot_t2 (stateLim hν), wot_addGroup (stateLim hν), wot_smul (stateLim hν),
      fun d => LinearMap.range (stageHom hν d).toLinearMap,
      nested (stageHom hν) (stage_step hν), ?_, ?_, ?_, ?_, stage_dense hν⟩
    · intro d
      letI := finite_blocks d
      apply Module.Finite.of_surjective (stageHom hν d).toLinearMap.rangeRestrict
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    · intro d; exact ⟨1,map_one (stageHom hν d)⟩
    · rintro d _ ⟨x,rfl⟩; exact ⟨star x,map_star (stageHom hν d) x⟩
    · rintro d _ ⟨x,rfl⟩ _ ⟨y,rfl⟩; exact ⟨x*y,map_mul (stageHom hν d) x y⟩
  · intro k a N hn limit
    rw [stage_trace]
    exact sector_limit a N hn (icc hν) limit
end State
end
end EmergentSpaceTime
