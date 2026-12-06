import SlabHeat3D.Pair194Product
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J k

theorem diff_leg194 (D : G) (h : Fin k) (K H : X) :
    leg194 D h (K-H)=leg194 D h K-leg194 D h H := by
  funext x
  simp only [leg194,Pi.sub_apply,mul_sub,sum_sub_distrib]

/-- Uniform in the board. The second bound retains every term with
two or more covariance replacements, also on a punctured leg set. -/
theorem multi_edge194 {D : G} {r : ℝ} (hd : ‖D‖≤r) (hr : r≤1)
    (t : Finset (Fin k)) (K : X) :
    cLength (partial194 D t K-K)≤3^t.card*r*cLength K ∧
    cLength (partial194 D t K-K-∑ h ∈ t,leg194 D h K)≤3^t.card*r^2*cLength K := by
  have rp := (norm_nonneg D).trans hd
  have kp := coeff_nonneg K
  have leg (h : Fin k) (H : X) : cLength (leg194 D h H)≤r*cLength H :=
    (coeff_of_square (x:=leg194 D h H) (y:=H) (norm_nonneg D)
      (leg_mass194 D h H)).trans (mul_le_mul_of_nonneg_right hd (coeff_nonneg H))
  induction t using Finset.induction_on with
  | empty =>
    have z : cLength (0:X)=0 := by simp [cLength,cMass]
    simp only [empty194,sub_self,sum_empty,z]
    exact ⟨by positivity,by positivity⟩
  | @insert h t ht ih =>
    let H := partial194 D t K
    let E := H-K
    have l : cLength (leg194 D h E)≤3^t.card*r^2*cLength K :=
      (leg h E).trans ((mul_le_mul_of_nonneg_left ih.1 rp).trans (le_of_eq (by ring)))
    have one : (1:ℝ)≤3^t.card := one_le_pow₀ (by norm_num)
    rw [insert194 D ht,card_insert_of_notMem ht,pow_succ,sum_insert ht]
    constructor
    · have eq : H+leg194 D h H-K=E+leg194 D h E+leg194 D h K := by
        unfold E; rw [diff_leg194]; abel
      rw [eq]
      refine (coeff_add _ _).trans ((add_le_add ((coeff_add _ _).trans
        (add_le_add ih.1 l)) (leg h K)).trans ?_)
      have b := mul_le_mul_of_nonneg_right one (mul_nonneg rp kp)
      have c := mul_le_mul_of_nonneg_left hr (show 0≤(3:ℝ)^t.card*r*cLength K by positivity)
      linarith only [b,c]
    · have eq : H+leg194 D h H-K-(leg194 D h K+∑ i ∈ t,leg194 D i K)=
          (E-∑ i ∈ t,leg194 D i K)+leg194 D h E := by
        unfold E; rw [diff_leg194]; abel
      rw [eq]
      refine (coeff_add _ _).trans ((add_le_add ih.2 l).trans ?_)
      linarith only [show 0≤(3:ℝ)^t.card*r^2*cLength K by positivity]

end
end SlabHeat3D.EulerSum
