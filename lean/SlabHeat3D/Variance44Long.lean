import SlabHeat3D.Variance44Power
import SlabHeat3D.Variance44Chart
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
local notation "Vol" => slabVolume n M

local notation "Ph" => Phase n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def tailTest44 (W : Root) (A : J → J → ℂ) (L T ξ : ℝ) :=
  energyAppellTensor 1 (referenceGibbs W) (long44 W A L T ξ)

theorem tail44_integral (A : J → J → ℂ) (L T ξ : ℝ) (x : Ph) :
    tailTest44 U A L T ξ x=∫ t in Ioc L T,portPhase ξ t*output44 U A t x := by
  have c (i) : IntegrableOn (fun t => (energyAppell 1 H i x:ℂ)*
      (portPhase ξ t*slots44 U A t 1 i)) (Ioc L T) :=
    (continuous_const.mul ((phase_cont ξ).mul (slots44_cont p a s A 1 i))).integrableOn_Ioc
  simp only [tailTest44,output44,energyAppellTensor,long44,←integral_const_mul,mul_sum,
    mul_left_comm (portPhase ξ _) ((energyAppell _ _ _ _:ℝ):ℂ)]
  exact (integral_finset_sum _ (fun i _ => c i)).symm

/-- Mirror oddness removes the actual mean, so the variance in (103)
bounds the full physical norm in (127), even for an empty time cut. -/
theorem tail44_power {A : J → J → ℂ} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (L T ξ : ℝ) :
    let X := long44 U A L T ξ
    Real.sqrt (testPower ν 1 ε (tailTest44 U A L T ξ))≤
      wickBound44 ν*((Real.sqrt Vol)⁻¹*cLength X+sixTraces44 (delta44 U ν ε) X) := by
  intro X
  have r (b) : X (flip44 b)= -X b := by
    simp only [X,long44,slots44_mirror p a s odd,mul_neg,integral_neg]
  let f := energyAppellTensor 1 H X
  have i : Integrable f G := mean_integrable p a s G (Or.inl rfl) (energy_tensor_growth _ _ _)
  have h := (true_slab_reflection (n:=n) (M:=M) ν ε).hasLaw.integral_comp i.aestronglyMeasurable
  change (∫ x,f (slabReflection x) ∂G)=∫ x,f x ∂G at h
  have v (x) : f (slabReflection x)= -f x := odd44_test p a s r x
  simp_rw [v,integral_neg] at h
  have z : (∫ x,f x ∂G)=0 := by
    have t : (2:ℂ)*(∫ x,f x ∂G)=0 := by linear_combination -h
    exact (mul_eq_zero.mp t).resolve_left (by norm_num)
  have g := r12_103_fourth p a s X
  change Real.sqrt (testPower ν 1 ε (fun x => f x-(∫ y,f y ∂G)))≤_ at g
  simp only [z,sub_zero] at g
  exact g

end
end SlabHeat3D.EulerSum
