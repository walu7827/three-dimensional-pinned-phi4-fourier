import SlabHeat3D.SixthMiddleLimit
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

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Quad" => J → J → ℂ

local notation "Six" => Fin 6 → J

def flip148 : (Fin 6 → J) ≃ (Fin 6 → J) :=
  Equiv.arrowCongr (Equiv.refl _) packetMirror

theorem rows148_mirror {A : Quad} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) (i : S) (j : Fin 4) (b : J) :
    fourLabelRows U A t (mirrorSite i) j (packetMirror b)=
      sign44 j*fourLabelRows U A t i j b := by
  have h := polar_flow_mirror p a s t i b
  simp only [return_site_row] at h
  fin_cases j <;> norm_num [sign44,fourLabelRows,h,polar_momentum_mirror p a s odd] <;>
    intro q <;> exfalso <;> revert q <;> decide

theorem label148_mirror {A : Quad} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) (b : Six) :
    labelledSixth U A t (flip148 b)= -labelledSixth U A t b := by
  have q (l : S) (j : J) : energyPositionRow U⁻¹ (mirrorSite l) (packetMirror j)=
      energyPositionRow U⁻¹ l j := by
    have h := polar_site_mirror p a s l j
    simpa only [return_site_row] using h
  have sign (d : Fin 4) : sign44 d*(∏ j : Fin 3,sign44 (Equiv.swap 0 d j.succ))= -1 := by
    have h : (∏ j,sign44 j)= -1 := by
      rw [Fin.prod_univ_four]
      change (1:ℂ)*1*1*(-1)= -1
      ring
    rw [←Equiv.prod_comp (Equiv.swap 0 d),Fin.prod_univ_succ,Equiv.swap_apply_left] at h
    exact h
  unfold labelledSixth
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [←mirrorSite.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←mirrorSite.sum_comp,←sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [←sum_neg_distrib]
  refine sum_congr rfl fun d _ => ?_
  have z (j) : flip148 b j=packetMirror (b j) := rfl
  have v := rows148_mirror p a s odd t i d (.inr l)
  change fourLabelRows U A t (mirrorSite i) d (.inr (mirrorSite l))=_ at v
  simp only [attachThree,attachLeg,slotTail,rowTensor,z,q,v,rows148_mirror p a s odd,
    prod_mul_distrib]
  linear_combination (norm := ring)
    (fourLabelRows U A t i d (.inr l) *
      ((energyPositionRow U⁻¹ l (b 0):ℂ)*((energyPositionRow U⁻¹ l (b (Fin.succ 0)):ℂ)*
        ((energyPositionRow U⁻¹ l (b (Fin.succ (Fin.succ 0))):ℂ)*
          ∏ j : Fin 3,fourLabelRows U A t i (Equiv.swap 0 d j.succ) (b j.succ.succ.succ))))) *
    sign d

end
end SlabHeat3D.EulerSum
