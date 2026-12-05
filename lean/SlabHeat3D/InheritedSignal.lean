import SlabHeat3D.LayerIntegration
import SlabHeat3D.ThreeFreeLabels
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "V" => slabVolume n M

def inheritedSignal (B : Mat) (w : ℝ → ℂ) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool)
    (K : ComplexSlots J (k+1)) (z : (Fin d → J) × I) (i : I) (t : ℝ) :=
  w t*inheritedTail B t h e c K i z.2 z.1

theorem inherited_signal_mem (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1))
    (z : (Fin d → J) × I) (i : I) :
    MemLp (inheritedSignal B w h e c K z i) 2 μ :=
  weighted_cont_mem hw (inherited_cont B h e c K i z.2 z.1)

theorem inherited_signal_mass (B : Mat) (w : ℝ → ℂ) (t h : ℝ)
    (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) :
    (∑ z,cMass (fun i => inheritedSignal B w h e c K z i t))=
      ‖w t‖^2*(∑ i,∑ j,cMass (inheritedTail B t h e c K i j)) := by
  simp only [cMass,inheritedSignal,norm_mul,mul_pow]
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  rw [Fintype.sum_prod_type,sum_comm]

theorem inherited_integral_identity (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ)
    (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool) (K : ComplexSlots J (k+1)) :
    cMass (timedRead B h (skipMark (skipMark (skipMark e))) c
      (layerIntegral B R w (rawRise B⁻¹ K)))=
      ∑ z,cMass (fun x => ∫ t,threeSignal B (inheritedSignal B w h e c K z) x t ∂μ) := by
  rw [read_three_mass]
  apply sum_congr rfl; intro z _
  congr 1; funext x
  rw [layer_read B hw]
  apply integral_congr_ae; filter_upwards with t
  have a := congrFun (inherited_read_identity B t h e c K z.2)
    (slotCons x.1 (slotCons x.2.1 (slotCons x.2.2 z.1)))
  simp only [sum_apply,attachThree,attachLeg,slot_head_cons,slot_tail_cons] at a
  rw [a,mul_sum]
  unfold threeSignal
  apply sum_congr rfl; intro i _
  simp only [initialThree,initialReading,inheritedSignal,Complex.ofReal_mul]
  ring
end
end SlabHeat3D
