import EmergentSpaceTime.Finite
import Mathlib.Analysis.SpecificLimits.Basic

namespace EmergentSpaceTime
open Filter Topology
noncomputable section

def particles (ν : ℝ) (m : ℕ) := ⌊ν*m⌋₊

theorem particles_le {ν : ℝ} (h : ν ≤ 1) (m : ℕ) : particles ν m ≤ m :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg m) h)

theorem particles_grow {ν : ℝ} (h : 0 < ν) : Tendsto (particles ν) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h)

theorem filling {ν : ℝ} (h : 0 ≤ ν) :
    Tendsto (fun m : ℕ => (particles ν m : ℝ) / m) atTop (𝓝 ν) :=
  (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop

theorem canonical_limit {d : ℕ} (A : Blocks d) {ν : ℝ} (h : ν ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (particles ν) atTop atTop ∧
    Tendsto (fun m => (restrictN m (particles ν m) A).trace /
      (m.choose (particles ν m) : ℂ)) atTop (𝓝 (state ν A)) :=
  ⟨particles_grow h.1,sector_limit A _ (particles_le h.2.le) ⟨h.1.le,h.2.le⟩ (filling h.1.le)⟩

end
end EmergentSpaceTime
