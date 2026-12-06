import SlabHeat3D.BranchPolynomial
import SlabHeat3D.PacketMirrorTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

theorem normalized_hs_nonneg (A : J → J → ℂ) : 0≤normalizedHSSq A :=
  div_nonneg (sum_nonneg fun _ _ => c_mass_nonneg _) slab_volume_pos.le

theorem normalized_hs_mul (c : ℂ) (A : J → J → ℂ) :
    normalizedHSSq (fun i j => c*A i j)=‖c‖^2*normalizedHSSq A := by
  simp only [normalizedHSSq,cMass,norm_mul,mul_pow,←mul_sum,mul_div_assoc]

private theorem hs_average_bound (A B : J → J → ℂ) :
    normalizedHSSq (fun i j => (A i j+B i j)/2)≤
      (normalizedHSSq A+normalizedHSSq B)/2 := by
  unfold normalizedHSSq
  exact (div_le_div_of_nonneg_right (hs_midpoint A B) slab_volume_pos.le).trans_eq (by ring)

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
abbrev BoardMatrices (d : ℕ → ℕ) := ∀ n,
  SlabCoord (Site n (d n)) → SlabCoord (Site n (d n)) → ℂ


/-- The comparison in R12 §5 uses the physical volume, including both walls. -/
def HSNear (A B : BoardMatrices m) : Prop :=
  Tendsto (fun n => normalizedHSSq (fun i j => A n i j-B n i j)) atTop (𝓝 0)

variable {A B C D : BoardMatrices m}

theorem HSNear.refl (A : BoardMatrices m) : HSNear A A := by
  simp [HSNear,normalizedHSSq,cMass]

theorem HSNear.mid (h : HSNear A B) (k : HSNear C D) :
    HSNear (fun n i j => (A n i j+C n i j)/2) (fun n i j => (B n i j+D n i j)/2) := by
  unfold HSNear at *
  have t := (h.add k).div_const 2
  rw [zero_add,zero_div] at t
  refine squeeze_zero (fun _ => normalized_hs_nonneg _) (fun n => ?_) t
  rw [show (fun i j => (A n i j+C n i j)/2-(B n i j+D n i j)/2)=
    (fun i j => ((A n i j-B n i j)+(C n i j-D n i j))/2) by funext i j; ring]
  exact hs_average_bound _ _

theorem HSNear.add (h : HSNear A B) (k : HSNear C D) :
    HSNear (fun n i j => A n i j+C n i j) (fun n i j => B n i j+D n i j) := by
  have t := h.mid k
  unfold HSNear at *
  have u := t.const_mul (‖(2:ℂ)‖^2)
  rw [mul_zero] at u
  apply u.congr
  intro n
  rw [←normalized_hs_mul]
  congr 1
  funext i j
  ring

theorem HSNear.trans (h : HSNear A B) (k : HSNear B C) : HSNear A C := by
  have t := h.add k
  unfold HSNear at *
  apply t.congr
  intro n
  congr 1
  funext i j
  ring

theorem HSNear.transpose (h : HSNear A B) :
    HSNear (fun n i j => A n j i) (fun n i j => B n j i) := by
  unfold HSNear at *
  apply h.congr
  intro n
  unfold normalizedHSSq cMass
  rw [sum_comm]

theorem HSNear.reflect (h : HSNear A B) :
    HSNear (fun n i j => -A n (packetMirror i) (packetMirror j))
      (fun n i j => -B n (packetMirror i) (packetMirror j)) := by
  unfold HSNear at *
  apply h.congr
  intro n
  unfold normalizedHSSq
  rw [←hs_negative_permutation packetMirror]
  simp only [neg_sub_neg,neg_sub]

theorem hs_near_sum {ι : Type*} (s : Finset ι) (F G : ι → BoardMatrices m)
    (h : ∀ l,HSNear (F l) (G l)) :
    HSNear (fun n i j => ∑ l ∈ s,F l n i j) (fun n i j => ∑ l ∈ s,G l n i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact HSNear.refl _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

end
end SlabHeat3D
