import SlabHeat3D.DrivenBathFormula
import SlabHeat3D.BathWindowKernel
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

variable {α δ B : ℝ}

/-- R13 (119), the prescribed difference of the two R1 time-averaged bath
readings under the original y exp(-y) window. -/
def bathWindowGap (ν ℓ α δ B : ℝ) (F : ℝ × PacketPoint → ℂ) :=
  ∫ y in Ioc (α*δ*ℓ) (α*B*ℓ),((y*Real.exp (-y):ℝ):ℂ)*
    (bathAverage ν (freeExit ν ℓ) (y/α)-bathAverage ν (drivenExit ν ℓ F) (y/α))

private theorem kernel_time (p : 0<ν) (hl : 0<ℓ) {y : ℝ} (ht : y/α≤ℓ*B)
    {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p (drivenTime p ℓ B) F) :
    (∫ b in Ioc 0 (ℓ*B),bathWindowKernel p ℓ α (drivenTime p ℓ B) b y)=
      ((y*Real.exp (-y):ℝ):ℂ)*
        (bathAverage ν (freeExit ν ℓ) (y/α)-bathAverage ν (drivenExit ν ℓ F) (y/α)) := by
  let h := drivenTime p ℓ B
  let G := fun b => responsePair (faceDrive p ℓ (y/α-b)) (h b)
  let c := (-(ℓ:ℂ))*((y*Real.exp (-y)/(y/α):ℝ):ℂ)
  have a (b : ℝ) : bathWindowKernel p ℓ α h b y=c*(Iic (y/α)).indicator G b := by
    unfold bathWindowKernel faceWeightIntegrand
    dsimp only
    by_cases u : b≤y/α
    · rw [if_pos u,indicator_of_mem (show b ∈ Iic (y/α) from u),response_pair_smul]
      exact (mul_assoc _ _ _).symm
    · rw [if_neg u,indicator_of_notMem (show b ∉ Iic (y/α) from u),mul_zero]
      have z : responsePair 0 (h b)=0 := by
        unfold responsePair
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero ℂ 2 ρ] with x k
        rw [k,Pi.zero_apply,zero_mul]
      rw [z,mul_zero]
  have t : Ioc 0 (ℓ*B) ∩ Iic (y/α)=Ioc 0 (y/α) := by
    ext b
    exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,u.2.trans ht⟩,u.2⟩⟩
  change (∫ b in Ioc 0 (ℓ*B),bathWindowKernel p ℓ α h b y)=_
  simp_rw [a]
  rw [integral_const_mul,setIntegral_indicator measurableSet_Iic,t,(bath_difference p hl ht e).2]
  unfold c G h
  rw [Complex.ofReal_div]
  ring

theorem driven_window_target (p : 0<ν) (hl : 0<ℓ) (ha : 0<α) (hd : 0<δ) (hB : δ≤B)
    {F : ℝ × PacketPoint → ℂ} (e : RepresentsCollision p (drivenTime p ℓ B) F) :
    IntegrableOn (fun y => ((y*Real.exp (-y):ℝ):ℂ)*
      (bathAverage ν (freeExit ν ℓ) (y/α)-bathAverage ν (drivenExit ν ℓ F) (y/α)))
      (Ioc (α*δ*ℓ) (α*B*ℓ)) ∧
    parityTimePair (faceWeightVector p ℓ α δ B) (drivenTime p ℓ B)=bathWindowGap ν ℓ α δ B F := by
  let h := drivenTime p ℓ B
  have i := bath_window_kernel_integrable p hl ha hd B h
  have t : (fun y => ∫ b in Ioc 0 (ℓ*B),bathWindowKernel p ℓ α h b y)
      =ᵐ[volume.restrict (Ioc (α*δ*ℓ) (α*B*ℓ))]
      (fun y => ((y*Real.exp (-y):ℝ):ℂ)*
        (bathAverage ν (freeExit ν ℓ) (y/α)-bathAverage ν (drivenExit ν ℓ F) (y/α))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact kernel_time p hl ((div_le_iff₀ ha).mpr (hy.2.trans_eq (by ring))) e
  refine ⟨i.integral_prod_right.congr t,Eq.trans ?_
    ((integral_integral_swap (f:=bathWindowKernel p ℓ α h) i).trans (integral_congr_ae t))⟩
  apply integral_congr_ae
  filter_upwards [face_weight_ae p ℓ α δ B] with b v
  rw [v]
  exact bath_window_kernel_pair p hl ha hd hB h b

end
end SlabHeat3D
