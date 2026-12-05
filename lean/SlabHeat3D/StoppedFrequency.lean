import SlabHeat3D.StoppedRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs

private theorem phase_change (ξ ζ : ℝ) {b t : ℝ} (h : t ∈ Ioc (0:ℝ) b) :
    ‖portPhase ξ t-portPhase ζ t‖≤|ξ-ζ| *b := by
  have e : portPhase ξ t-portPhase ζ t=
      (Complex.exp (Complex.I*((((ξ-ζ)*t):ℝ):ℂ))-1)*portPhase ζ t := by
    unfold portPhase
    rw [sub_mul,one_mul,←Complex.exp_add]
    push_cast
    ring_nf
  rw [e,norm_mul,port_phase_unit,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos h.1]
  exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)

private theorem face_change (v : Bool) (x : J → ℂ) (ξ ζ : ℝ) {b : ℝ} (hb : 0≤b) :
    cLength (faceAction W x v (portPhase ξ) (Ioc 0 b)-
      faceAction W x v (portPhase ζ) (Ioc 0 b))≤|ξ-ζ| *b*cLength x/2 := by
  let L := |ξ-ζ| *b
  have p : 0≤L := mul_nonneg (abs_nonneg _) hb
  have a (r : ℝ) (i : J) : IntegrableOn (fun t => faceIntegrand W x v (portPhase r) t i)
      (Ioc 0 b) volume := (face_integrand_cont _ _ _ (port_phase_cont _) _).integrableOn_Ioc
  have e : faceAction W x v (portPhase ξ) (Ioc 0 b)-faceAction W x v (portPhase ζ) (Ioc 0 b)=
      faceAction W x v (fun t => portPhase ξ t-portPhase ζ t) (Ioc 0 b) := by
    funext i
    rw [Pi.sub_apply,faceAction,faceAction,←integral_sub (a ξ i) (a ζ i),faceAction]
    simp only [faceIntegrand,sub_mul]
  rw [e]
  refine (face_action_bound hν he hs x v hb measurableSet_Ioc Ioc_subset_Icc_self
    ((port_phase_cont ξ).sub (port_phase_cont ζ)) p (fun _ h => phase_change ξ ζ h)).trans ?_
  refine (mul_le_mul_of_nonneg_left (restricted_face_energy hν he hs x v hb Ioc_subset_Icc_self)
    (mul_nonneg p (Real.sqrt_nonneg _))).trans_eq ?_
  change L*Real.sqrt (1/2)*(Real.sqrt (1/2)*cLength x)=L*cLength x/2
  nlinarith only [congrArg (fun r => L*cLength x*r) (Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2))]

private theorem split_stop (x : J → ℂ) (ξ : ℝ) {b : ℝ} (hb : 0≤b) :
    (fun i => ∑ j,faceHessian W ξ i j*x j)=
      signedRead W x ξ (Ioc 0 b)+signedRead W x ξ (Ioi b) := by
  rw [←signed_read_full hν he hs]
  funext i
  have u := ((full_face_energy (n:=n) (M:=M) hν unitSpring he hs).test_bound
    (signed_ports_bound M) le_rfl le_rfl ξ (Pi.single i 1) x).1
  have a := setIntegral_union
    (Set.disjoint_left.mpr (fun _ (ht : _ ∈ Ioc 0 b) (hu : _ ∈ Ioi b) => (not_lt_of_ge ht.2) hu))
    measurableSet_Ioi (u.mono_set (fun _ ht => ht.1)) (u.mono_set (Ioi_subset_Ioi hb))
  rw [Ioc_union_Ioi_eq_Ioi hb] at a
  exact a

/-- R6 (44)–(50) at the frequency of R13. Pay the phase change only up
to the stopping time. Both infinite tails use the surviving vector. -/
theorem stopped_frequency (x : J → ℂ) (ξ ζ : ℝ) {b : ℝ} (hb : 0≤b) :
    cLength ((fun i => ∑ j,faceHessian W ξ i j*x j)-
      (fun i => ∑ j,faceHessian W ζ i j*x j))≤
      |ξ-ζ| *b*cLength x+cLength (slabEvolution W b x) := by
  rw [split_stop hν he hs x ξ hb,split_stop hν he hs x ζ hb,add_sub_add_comm]
  refine (coeff_add _ _).trans (add_le_add ?_ ?_)
  · rw [signed_read_split _ _ _ Ioc_subset_Icc_self,signed_read_split _ _ _ Ioc_subset_Icc_self,
      sub_sub_sub_comm]
    exact (coeff_sub _ _).trans ((add_le_add (face_change hν he hs false x ξ ζ hb)
      (face_change hν he hs true x ξ ζ hb)).trans_eq (by ring))
  · exact (coeff_sub _ _).trans ((add_le_add (signed_read_tail hν he hs x ξ hb)
      (signed_read_tail hν he hs x ζ hb)).trans_eq (by ring))

end
end SlabHeat3D
