import SlabHeat3D.Transfer44Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

/-- Leave the oscillatory phase inside the physical contraction until
taking the norm. Enlarge the scalar integral to the whole positive window
and restore the factor n ε² exactly. -/
theorem transfer44_time (hp : 0<ε) (A : Mat) {L B : ℝ} (l : 0≤L) (b : 0≤B) (ξ : ℝ) :
    positionLong44 U ν ε A L (B*n) ξ≤
      ((n:ℝ)*ε^2)*(∫ t in Ioc (0:ℝ) B,scaledRead44 U ν ε A (n*t)) := by
  let F := fun t (i : J × J) => positionTrace44 U (delta44 U ν ε) A t i.1 i.2
  let g := fun t => cLength (F t)
  have c (i) : Continuous (fun t => F t i) := transfer44_cont p a s A _ _ _
  have cg : Continuous g := reading_length_cont c
  have e := length_integral_le (μ:=volume.restrict (Ioc L (B*n)))
    (f:=fun t i => portPhase ξ t*F t i)
    (fun i => ((phase_cont ξ).mul (c i)).integrableOn_Ioc) cg.integrableOn_Ioc
    (Eventually.of_forall fun t => by rw [length_mul,port_phase_unit,one_mul])
  have w : (∫ t in Ioc L (B*n),g t)≤∫ t in Ioc 0 (B*n),g t :=
    setIntegral_mono_set cg.integrableOn_Ioc (Eventually.of_forall fun _ => coeff_nonneg _)
      (Eventually.of_forall fun _ ht => ⟨l.trans_lt ht.1,ht.2⟩)
  unfold positionLong44 size44 rowHS
  simp_rw [same44_integral p a s]
  refine (mul_le_mul_of_nonneg_left (e.trans w) (show 0≤(Real.sqrt Vol)⁻¹ by positivity)).trans_eq ?_
  rw [←integral_const_mul]
  change (∫ t in Ioc 0 (B*n),size44 (positionTrace44 U (delta44 U ν ε) A t))=_
  simp_rw [transfer44_rescale p a s hp]
  rw [integral_const_mul]
  have t := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=B)
    (scaledRead44 U ν ε A) (n:ℝ)
  rw [mul_zero,mul_comm (n:ℝ) B,intervalIntegral.integral_of_le b,
    intervalIntegral.integral_of_le (mul_nonneg b (Nat.cast_nonneg _)),smul_eq_mul] at t
  rw [←t]
  ring

theorem transfer44_uniform (hp : 0<ε) {A : Mat} {K : ℝ} (k : 0≤K) (h : PairBound A K)
    {L B : ℝ} (l : 0≤L) (b : 0≤B) (ξ : ℝ) :
    positionLong44 U ν ε A L (B*n) ξ≤((n:ℝ)*ε^2)*(B*positionCost44 ν K) := by
  refine (transfer44_time p a s hp A l b ξ).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have c := (scaledRead44_cont p a s A).comp
    (show Continuous (fun t : ℝ => (n:ℝ)*t) from continuous_const.mul continuous_id)
  have e := setIntegral_mono_on (μ:=volume) (s:=Ioc (0:ℝ) B)
    c.integrableOn_Ioc (continuous_const (y:=positionCost44 ν K)).integrableOn_Ioc
    measurableSet_Ioc (fun t ht => transfer44_bound p a s hp k h
      (mul_nonneg (Nat.cast_nonneg n) ht.1.le))
  rw [←intervalIntegral.integral_of_le b (f:=fun _ => positionCost44 ν K),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  exact e

end
end SlabHeat3D.EulerSum
