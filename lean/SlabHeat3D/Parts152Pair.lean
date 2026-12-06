import SlabHeat3D.Parts152Drift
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
local notation "P" => native44 U
open Matrix

theorem point152_pair {A : Mat} {d m t : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0≤t) (y z : Fin 4) (f : ℝ → S → ℂ) (hm : 0≤m)
    (b : ∀ i,‖f t i‖≤m) (ξ : ℝ) :
    PairBound (point152 U A y z f ξ t) (m*longRows44 ν d^2) := by
  have g : ReturnFrame (diagonal (f t)) m := by
    intro x
    apply packet_diag_bound hm
    intro i
    simp [diagonal_apply,mul_ite]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (b i) (norm_nonneg _))
  have rows := (long44_rows p a s k h t ht).1
  have q := input_pair_scale (return_sandwich_bound hm (row_frame_pair g) (rows y) (rows z))
    (portPhase ξ t)
  rw [port_phase_unit,one_mul,mul_assoc,←sq] at q
  have e : (point152 U A y z f ξ t : J → J → ℂ)=
      fun i j => portPhase ξ t*returnSandwich (diagonal (f t)) (P A t y) (P A t z) i j := by
    funext i j
    simp [point152,returnSandwich,cPair,diagonal_apply,mul_ite,ite_mul,mul_left_comm,mul_assoc]
  rw [e]
  exact q

theorem lift152_pair {A : Mat} {d m L T : ℝ} (k : 0≤d) (h : PairBound A d)
    (l : 0≤L) (u : L≤T) (y z : Fin 4) (f : ℝ → S → ℂ)
    (c : ∀ i,Continuous (fun t => f t i)) (hm : 0≤m)
    (b : ∀ t,0≤t → ∀ i,‖f t i‖≤m) (ξ : ℝ) :
    PairBound (lift151 U A y z f L T ξ) ((T-L)*(m*longRows44 ν d^2)) := by
  let F := point152 U A y z f ξ
  have e := point152_cont U A y z f c ξ
  intro x r
  change ‖cPair (fun i j => ∫ t in Icc L T,F t i j) x r‖≤_
  rw [input_pair_integral (K:=F) (fun i j => (e i j).integrableOn_Icc)]
  have g : Continuous (fun t => cPair (F t) x r) := by
    unfold cPair
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_const.mul (e i j)).mul continuous_const
  refine (norm_integral_le_integral_norm _).trans ?_
  have q : (∫ t in Icc L T,‖cPair (F t) x r‖)≤
      ∫ _t in Icc L T,m*longRows44 ν d^2*cLength x*cLength r := by
    refine integral_mono_ae g.norm.integrableOn_Icc (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact point152_pair p a s k h (l.trans ht.1) y z f hm (b t (l.trans ht.1)) ξ x r
  refine q.trans_eq ?_
  rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr u),
    smul_eq_mul]
  ring

end
end SlabHeat3D.EulerSum
