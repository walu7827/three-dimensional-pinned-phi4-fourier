import SlabHeat3D.PropagatedSection
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {n M k : ℕ} [NeZero M] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n) (hs : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
variable {T : ℝ}
local notation "μ₀" => volume.restrict (Icc (0:ℝ) T)

variable (b : ℝ → ℂ) (K : ℝ → ComplexSlots (SlabCoord (Site n M)) 2)

/-- The actual frequency integrand at a single left time s in (181). -/
def densitySlice (T η s : ℝ) :=
  b η*(portPhase (η/n) s*sourceRead ν g ε T (η/n) (energyAppellTensor U γ
    (complexRaise U⁻¹ (propagateSlots U s (complexRaise U⁻¹ (K η))))))

/-- R21 (181). This density includes the common frequency integral. -/
def signedTimeDensity (T s : ℝ) := ∫ η,densitySlice hν hg he hs b K T η s

def raisedReadMap (T η : ℝ) : ComplexSlots J 4 →ₗ[ℂ] ℂ :=
  b η • ((appellReadMap (ν:=ν) (g:=g) (ε:=ε) U T (η/n)).comp (complexRaiseMap U⁻¹))

local notation "L" => raisedReadMap hν hg he hs b T
local notation "F" => densitySlice hν hg he hs b K T

include hn in
theorem raised_read_eq (ht : 0≤T) (η : ℝ) (x : ComplexSlots J 4) :
    L η x=b η*sourceRead ν g ε T (η/n) (energyAppellTensor U γ (complexRaise U⁻¹ x)) := by
  rw [appell_read_map_eq hν hg he hn ht]
  rfl

include hn in
theorem density_slice_eq (ht : 0≤T) (η t : ℝ) :
    F η t=portPhase (η/n) t*L η (propagateSlots U t (complexRaise U⁻¹ (K η))) := by
  rw [raised_read_eq hν hg he hn hs b ht,densitySlice,mul_left_comm]

include hn in
theorem density_slice_section (ht : 0≤T) {w : ℝ → ℂ} (hw : MemLp w 2 μ₀)
    (h : ∀ v,LatePhaseZero b n T (fun η => K η v)) : DensitySection T w F := by
  classical
  have e : F=fun η t => portPhase (η/n) t*L η (propagateSlots U t (complexRaise U⁻¹ (K η))) :=
    funext fun η => funext (density_slice_eq hν hg he hn hs b K ht η)
  rw [e]
  apply propagated_section U n hw L (fun η => complexRaise U⁻¹ (K η))
  intro v u
  let x := fun η => complexRaise U⁻¹ (K η) u
  let y := fun η => x η • (Pi.single v 1 : ComplexSlots J 4)
  have a (i) : LatePhaseZero b n T (fun η => y η i) := by
    simp only [y,Pi.smul_apply,smul_eq_mul,mul_comm (x _)]
    exact (late_raise U⁻¹ h u).scale _
  have z := (late_appell_read hν hg he hn ht U (late_raise U⁻¹ a)).integrable
  refine z.congr (ae_of_all _ fun η => ?_)
  apply (raised_read_eq hν hg he hn hs b ht η (y η)).symm.trans
  change L η (x η • (Pi.single v 1 : ComplexSlots J 4))=L η (Pi.single v 1)*x η
  rw [map_smul,smul_eq_mul,mul_comm]

end
end SlabHeat3D
