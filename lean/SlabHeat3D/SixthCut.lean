import SlabHeat3D.SixthReflection
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Quad" => J → J → ℂ

local notation "Six" => Fin 6 → J

/-- R17 (146) with the original energy coordinates and arbitrary common cut. -/
def cut148 (V : Root) (A : Quad) (L T ξ : ℝ) : ComplexSlots J 6 :=
  ∫ t in Icc L T,portPhase ξ t • symSlots (labelledSixth V A t)

theorem cut148_mirror {A : Quad} (h : ReturnInput A) {L : ℝ} (l : 0≤L)
    (T ξ : ℝ) (b : Six) : cut148 U A L T ξ (flip148 b)= -cut148 U A L T ξ b := by
  have hw : MemLp (portPhase ξ) 2 (volume.restrict (Icc 0 T)) := by
    simpa only [one_mul] using weighted_cont_mem (R:=T) (memLp_const (1:ℂ)) (phase_cont ξ)
  have i := (integrated_labelled_sixth U hw h.1).1.mono_measure
    (Measure.restrict_mono (Icc_subset_Icc_left l) le_rfl)
  have e (t : ℝ) : symSlots (labelledSixth U A t) (flip148 b)=
      -symSlots (labelledSixth U A t) b := by
    have q (v : Equiv.Perm (Fin 6)) : slotPerm v (flip148 b)=flip148 (slotPerm v b) := rfl
    simp only [symSlots,Pi.smul_apply,smul_eq_mul,sum_apply,Function.comp_apply,q,
      label148_mirror p a s h.2,sum_neg_distrib,mul_neg]
  rw [cut148,eval_integral (integrable_pi_iff.mp i),eval_integral (integrable_pi_iff.mp i)]
  simp only [Pi.smul_apply,smul_eq_mul,e,mul_neg,integral_neg]

end
end SlabHeat3D.EulerSum
