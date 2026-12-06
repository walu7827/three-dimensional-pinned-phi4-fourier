import SlabHeat3D.Double148Read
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

local notation "Six" => Fin 6 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Quad" => J → J → ℂ

/-- Of the four labelled factors of (130), precisely the momentum
row depends on the input. This keeps the original frequency weight. -/
theorem labelLinear148 (V : Root) (A B : Quad) (z : ℂ) (t : ℝ) (u : Six) :
    labelledSixth V (z • A+B) t u=z*labelledSixth V A t u+labelledSixth V B t u := by
  have e (i : S) (v : Fin 4) (b : J) (w : Fin 3 → J) (C : Quad) :
      fourLabelRows V C t i v b*(∏ j,fourLabelRows V C t i (Equiv.swap 0 v j.succ) (w j))=
      ∏ j,fourLabelRows V C t i j (slotCons b w (Equiv.swap 0 v j)) := by
    conv_rhs => rw [←Equiv.prod_comp (Equiv.swap 0 v),Fin.prod_univ_succ]
    simp [slotCons]
  have g (i : S) (b : J) : flowedMomentumRow V (z • A+B) t i b=
      z*flowedMomentumRow V A t i b+flowedMomentumRow V B t i b := by
    simp only [flowedMomentumRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    rw [show (∑ j,(coefficientEntry V t b j:ℂ)*(z*A (.inr i) j))=
        ∑ j,z*((coefficientEntry V t b j:ℂ)*A (.inr i) j) from
      sum_congr rfl fun _ _ => by ring]
  simp only [labelledSixth,sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
  let w := slotTail (slotTail (slotTail u))
  let q := fun b => (energyPositionRow V⁻¹ l b:ℂ)
  let c := q (u 0)*q (slotTail u 0)*q (slotTail (slotTail u) 0)
  have r (C : Quad) :
      fourLabelRows V C t i v (.inr l)*attachThree (energyPositionRow V⁻¹ l)
        (rowTensor (fun j : Fin 3 => fourLabelRows V C t i (Equiv.swap 0 v j.succ))) u=
      c*∏ j,fourLabelRows V C t i j (slotCons (.inr l) w (Equiv.swap 0 v j)) := by
    rw [←e]
    unfold c q w attachThree attachLeg rowTensor
    ring
  rw [r,r,r]
  simp only [Fin.prod_univ_four,fourLabelRows,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  norm_num [g]
  ring

theorem rawLinear148 (V : Root) (A B : Quad) (z : ℂ) (L T ξ : ℝ) (u : Six) :
    raw148 V (Matrix.of (z • A+B)) L T ξ u=
      z*raw148 V (Matrix.of A) L T ξ u+raw148 V (Matrix.of B) L T ξ u := by
  have h (C : Quad) : Continuous (fun t => portPhase ξ t*labelledSixth V C t u) := (phase_cont ξ).mul (labelled148_cont V (Matrix.of C) u)
  change (∫ t in Icc L T,portPhase ξ t*labelledSixth V (z • A+B) t u)=_
  simp_rw [labelLinear148,mul_add,mul_left_comm (portPhase _ _) z]
  have b : Continuous (fun t => z*(portPhase ξ t*labelledSixth V A t u)) := continuous_const.mul (h A)
  rw [integral_add b.integrableOn_Icc (h B).integrableOn_Icc,
    integral_const_mul]
  rfl

theorem doubleLinear148 (hn : 0<n) {T : ℝ} (ht : 0≤T) (L ξ : ℝ) (z : ℂ) (A B : Quad) :
    doubleRead148 U ν ε L T ξ (z • A+B)=
      z*doubleRead148 U ν ε L T ξ A+doubleRead148 U ν ε L T ξ B := by
  simp only [doubleRead148_sum p a s hn ht,collect148,rawLinear148,mul_sum,←sum_add_distrib,sum_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> ring

def doubleMap148 (hn : 0<n) {T : ℝ} (ht : 0≤T) (L ξ : ℝ) : Quad →ₗ[ℂ] ℂ :=
  { toFun := doubleRead148 U ν ε L T ξ
    map_add' := fun A B => by
      simpa only [one_smul,one_mul] using doubleLinear148 p a s hn ht L ξ 1 A B
    map_smul' := fun z A => by
      have h := doubleLinear148 (M:=M) p a s hn ht L ξ 1 0 0
      simp only [one_smul,add_zero,one_mul] at h
      have e : doubleRead148 U ν ε L T ξ 0=0 := by linear_combination -h
      simpa only [add_zero,e,smul_eq_mul,RingHom.id_apply] using
        doubleLinear148 p a s hn ht L ξ z A 0 }

end
end SlabHeat3D.EulerSum
