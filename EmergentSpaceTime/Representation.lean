import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

namespace EmergentSpaceTime
noncomputable section
open UniformSpace
open scoped ComplexOrder InnerProductSpace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace Representation
variable (φ : A →ₚ[ℂ] ℂ)
def Ω : φ.GNS := (φ.toPreGNS 1 : φ.GNS)

theorem apply_Ω (a : A) :
    φ.gnsStarAlgHom a (Ω φ) = (φ.toPreGNS a : φ.GNS) := by
  change φ.gnsNonUnitalStarAlgHom a (φ.toPreGNS 1 : φ.GNS) = _
  rw [φ.gnsNonUnitalStarAlgHom_apply_coe]
  change (φ.toPreGNS (a*1) : φ.GNS) = _
  rw [mul_one]

theorem vacuum (a : A) : ⟪Ω φ, φ.gnsStarAlgHom a (Ω φ)⟫_ℂ = φ a := by
  rw [apply_Ω]
  unfold Ω
  rw [Completion.inner_coe, φ.preGNS_inner_def]
  simp

theorem cyclic : DenseRange (fun a : A => φ.gnsStarAlgHom a (Ω φ)) := by
  intro x
  apply closure_mono _ (Completion.denseRange_coe x)
  rintro _ ⟨y,rfl⟩
  exact ⟨φ.ofPreGNS y, apply_Ω _ _⟩

/-- The actual double commutant of the mathlib GNS representation. -/
def algebra : VonNeumannAlgebra φ.GNS where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range φ.gnsStarAlgHom) : Set (φ.GNS →L[ℂ] φ.GNS))
  centralizer_centralizer' := by
    have h := StarSubalgebra.coe_centralizer_centralizer ℂ (Set.range φ.gnsStarAlgHom)
    exact (congrArg (fun s => Set.centralizer (Set.centralizer s)) h).trans
      ((by simp : Set.centralizer (Set.centralizer ((Set.range φ.gnsStarAlgHom ∪
        star (Set.range φ.gnsStarAlgHom)).centralizer.centralizer)) = _).trans h.symm)

theorem mem (a : A) : φ.gnsStarAlgHom a ∈ algebra φ := by
  change φ.gnsStarAlgHom a ∈ StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range φ.gnsStarAlgHom) : Set (φ.GNS →L[ℂ] φ.GNS))
  rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer_centralizer]
  intro y hy
  exact (hy _ (Or.inl ⟨a,rfl⟩)).symm

abbrev Operators := (algebra φ).toStarSubalgebra
def π : A →⋆ₐ[ℂ] Operators φ :=
  φ.gnsStarAlgHom.codRestrict (Operators φ) (mem φ)

end Representation
end
end EmergentSpaceTime
