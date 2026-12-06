import SlabHeat3D.Cross198Fill
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "X" => ComplexSlots J 6

def out198 (s : Pick198 1) : Equiv.Perm (Fin 4) :=
  (finSumFinEquiv (m:=1) (n:=3)).symm.trans (layout198 s)

theorem triple_pack198 (B : Matrix I I ℝ) (K : X) (a : Fin 3 → J) (i : I) :
    triple197 B (Equiv.refl _) K a i=∑ u : Fin 3 → J,
      ((∏ r,energyPositionRow B⁻¹ i (u r):ℝ):ℂ)*K (pack198 u a) := by
  rw [sum_slot_head]
  conv_rhs =>
    arg 2; ext x
    rw [sum_slot_head]
    arg 2; ext y
    rw [sum_slot_head]
  unfold triple197
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext y
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_unique,Fin.prod_univ_three]
  simp only [Complex.ofReal_mul]
  change (_:ℂ)*K (slotCons x (slotCons y (slotCons z a)))=
    ((energyPositionRow B⁻¹ i x:ℂ)*energyPositionRow B⁻¹ i y*energyPositionRow B⁻¹ i z)*
      K (slotCons x (slotCons y (slotCons z a)))
  ring

theorem send_pack198 (B : Matrix I I ℝ) (K : X) (s : Pick198 1) (a : Fin 4 → J) :
    send197 B false (triple197 B (Equiv.refl _) K) (slotPerm (out198 s) a)=
      ∑ u : Fin 3 → J,((∑ i : I,energyPositionRow B⁻¹ i (a (layout198 s (.inl 0)))*
        ∏ r,energyPositionRow B⁻¹ i (u r):ℝ):ℂ)*K (pack198 u (a ∘ remain198 s)) := by
  have h : slotPerm (out198 s) a 0=a (layout198 s (.inl 0)) := rfl
  have b : slotTail (slotPerm (out198 s) a)=a ∘ remain198 s := by
    funext i; fin_cases i <;> rfl
  simp only [send197,h,b,position_site_row,triple_pack198,Complex.ofReal_sum,
    Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end
end SlabHeat3D.EulerSum
