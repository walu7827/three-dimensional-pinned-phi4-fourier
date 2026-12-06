import SlabHeat3D.Cut148Select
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
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "R" => fourLabelRows U

theorem block148_mirror (l : S) (b : J) :
    energyBlock149 U G (mirrorSite l) (packetMirror b)=energyBlock149 U G l b := by
  have q (c : J) : energyPositionRow U⁻¹ (mirrorSite l) (packetMirror c)=
      energyPositionRow U⁻¹ l c := by
    simpa only [return_site_row] using polar_site_mirror p a s l c
  let σ := Equiv.arrowCongr (Equiv.refl (Fin 3)) (packetMirror (n:=n) (M:=M))
  unfold energyBlock149
  rw [←σ.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  have f (r) : σ z r=packetMirror (z r) := rfl
  have d (r) : slotCons (packetMirror b) (σ z) r=packetMirror (slotCons b z r) := by
    fin_cases r <;> rfl
  simp only [f,q,d,jointCumulant]
  congr 2
  funext k
  have t := (true_slab_reflection (n:=n) (M:=M) ν ε).hasLaw.integral_comp
    (linear_label_growth (fun i => energyLeg U (slotCons b z i)) k).1.continuous.aestronglyMeasurable
  change (∫ y,∏ i ∈ k,energyChart U (slabReflection y) (slotCons b z i) ∂G)=_ at t
  simp_rw [energy_chart_mirror p zero_le_one a s] at t
  exact t

theorem ordered148_mirror {A : Mat} (h : ReturnInput A) (t : ℝ) (i : S) (v w : Fin 4) :
    ordered150 U G A t (mirrorSite i) v w=
      sign44 v*sign44 w*ordered150 U G A t i v w := by
  unfold ordered150
  rw [←mirrorSite.sum_comp,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have e := rows148_mirror p a s h.2 t i v (.inr l)
  change R A t (mirrorSite i) v (.inr (mirrorSite l))=_ at e
  rw [e,←packetMirror.sum_comp]
  simp only [rows148_mirror p a s h.2,block148_mirror p a s,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem term148_mirror {A : Mat} (h : ReturnInput A) (L T ξ : ℝ) (v : Fin 4) (j : Fin 3)
    (b c : J) :
    let X := term152 U G A L T ξ v (pairedTail v j)
      (pairedTail v (pairedTail j 0)) (pairedTail v (pairedTail j 1))
    X (packetMirror b) (packetMirror c)= -X b c := by
  dsimp only [term152,Matrix.of_apply,lift151]
  rw [←integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [←mirrorSite.sum_comp,←mul_neg,←sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [ordered148_mirror p a s h,native44_mirror p a s h.2,native44_mirror p a s h.2]
  linear_combination (ordered150 U G A t i v (pairedTail v j)*
    (native44 U A t (pairedTail v (pairedTail j 0)) i b*
      native44 U A t (pairedTail v (pairedTail j 1)) i c))*sign44_product v j

end
end SlabHeat3D.EulerSum
