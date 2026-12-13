import SlabHeat3D.Crossing231Error
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {n M : ℕ} [NeZero M] {ν ε : ℝ}
variable (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Q" => (fun x : Phase n M => (sigma (Prod.snd x):ℂ))

variable {K : ℝ} {B : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ}

theorem trace_bound231 (hK : 0≤K) (b : PairBound B K) (t : ℝ) :
    ‖reversedQuadraticTrace (bracket230 W t) B‖≤(1/2)*K := by
  let u : Fin (n+1) → ℂ := Pi.single 0 1
  have hu : cMass u=1 := by rw [←c_length_sq,single_length,one_pow]
  rw [trace231 hu,norm_mul,norm_div,norm_one,Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h (q : FrameSpace) :
      ‖∑ i,test231 B (covariance230 W t) u (frameLabel n M q i)‖≤K := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g:=fun _ => K*(1/2))
      (fun i _ => test_bound231 b hK hu (covariance_bound230 p a s t) _)).trans_eq ?_
    rw [Fintype.sum_bool]
    ring
  simpa using norm_integral_le_of_norm_le_const (μ:=frameLaw) (ae_of_all _ h)

theorem bracket_cont231 (V : Mat) (i j : J) :
    ContinuousOn (fun t => bracket230 V t i j) (Ici 0) := by
  have c : Continuous (fun t => faceTimeHessian V t i j) := by
    simp only [faceTimeHessian,signed_ports_pair,fullFaceTrace]
    exact continuous_finset_sum _ fun o _ =>
      ((Complex.continuous_ofReal.comp (coefficient_cont V _ _)).mul continuous_const).mul
        (Complex.continuous_ofReal.comp (coefficient_cont V _ _))
  apply (intervalIntegral.continuous_primitive (μ:=volume)
    (fun a b => c.intervalIntegrable a b) 0).continuousOn.congr
  intro t ht
  exact (intervalIntegral.integral_of_le (show 0≤t from ht)).symm

theorem trace_cont231 (V : Mat) (B : J → J → ℂ) :
    ContinuousOn (fun t => reversedQuadraticTrace (bracket230 V t) B) (Ici 0) := by
  simp only [reversedQuadraticTrace,Complex.real_smul]
  apply continuousOn_const.mul
  apply continuousOn_const.mul
  exact continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ =>
    (continuousOn_const.mul (bracket_cont231 V i j)).mul continuousOn_const))

end
end SlabHeat3D
