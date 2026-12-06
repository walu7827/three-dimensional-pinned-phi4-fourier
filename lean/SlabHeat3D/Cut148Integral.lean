import SlabHeat3D.Cut148Chart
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
local notation "Mat" => Matrix J J ℂ

local notation "Ph" => Phase n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

theorem energy148_cont (V : Root) (μ : Measure Ph) (A : Mat) (v w y z : Fin 4) (b c : J) :
    Continuous (fun t => energyPoint148 V μ A t v w y z b c) :=
  continuous_finset_sum _ fun i _ => (ordered148_cont V μ A v w i).mul
    ((row148_cont V A i y b).mul (row148_cont V A i z c))

theorem eval148_term (A : Mat) (L T ξ : ℝ) (v w y z : Fin 4) (x : Ph) :
    eval148 U G x (pull148 U (term152 U G A L T ξ v w y z))=
      ∫ t in Icc L T,portPhase ξ t*eval148 U G x (energyPoint148 U G A t v w y z) := by
  have h (b c) : Continuous (fun t => two148 U G x b c*
      (portPhase ξ t*energyPoint148 U G A t v w y z b c)) :=
    continuous_const.mul ((phase_cont ξ).mul (energy148_cont U G A v w y z b c))
  simp only [eval148,pull148_term p a s,←integral_const_mul]
  simp only [mul_sum,mul_left_comm (portPhase _ _) (two148 _ _ _ _ _)]
  rw [integral_finset_sum _ (fun b _ => integrable_finset_sum _ fun c _ =>
    (h b c).integrableOn_Icc)]
  exact sum_congr rfl fun b _ => (integral_finset_sum _ fun c _ => (h b c).integrableOn_Icc).symm

theorem piece148_ordered (A : Mat) (L T ξ : ℝ) (x : Ph) :
    piece148 U G (raw148 U A L T ξ) (connected148 U G 1) x=
      ∑ j : Fin 4 × Fin 3,eval148 U G x (pull148 U (choice148 j (term152 U G A L T ξ))) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  have h (j : Fin 4 × Fin 3) :
      Continuous (fun t => portPhase ξ t*eval148 U G x (choice148 j (energyPoint148 U G A t))) :=
    (phase_cont ξ).mul (continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun c _ =>
      continuous_const.mul (energy148_cont U G A _ _ _ _ b c))
  rw [piece148,collect148_test,test148_raw]
  change (∫ t in Icc L T,portPhase ξ t*∑ u,probe148 U G (connected148 U G 1) 2 x u*labelledSixth U A t u)=_
  simp_rw [order148_sum]
  rw [show (fun t => portPhase ξ t*∑ j : Fin 4 × Fin 3,
      eval148 U G x (choice148 j (energyPoint148 U G A t)))=
      (fun t => ∑ j : Fin 4 × Fin 3,portPhase ξ t*
        eval148 U G x (choice148 j (energyPoint148 U G A t))) from funext fun _ => mul_sum _ _ _,
    integral_finset_sum _ (fun j _ => (h j).integrableOn_Icc)]
  exact sum_congr rfl fun _ _ => (eval148_term p a s A L T ξ _ _ _ _ x).symm

end
end SlabHeat3D.EulerSum
