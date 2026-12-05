import SlabHeat3D.ForceDiagonal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

theorem force_momentum_row (V : Root) {A : Quad} (sym : ∀ a b,A a b=A b a) (i : I) (x : Ph) :
    fderiv ℝ (fun y => wickTwo A (energyChart V y)) x (momentumDirection i)=
      ∑ b,A (.inr i) b*(energyChart V x b:ℂ) := by
  let l := fun b => Complex.ofRealCLM.comp (energyLeg V b)
  have d (b : J) : HasFDerivAt (fun y => (energyChart V y b:ℂ)) (l b) x :=
    (l b).hasFDerivAt
  have f := (HasFDerivAt.fun_sum (u:=univ) (fun (b : J) _ =>
    HasFDerivAt.fun_sum (u:=univ) (fun (c : J) _ =>
      (((d b).mul (d c)).sub_const (if b=c then (1:ℂ) else 0)).const_mul (A b c)))).const_mul
        (1/2:ℂ)
  have e (b : J) : l b (momentumDirection i)=if b=.inr i then 1 else 0 := by
    simp [l,energy_leg_momentum,apply_ite]
  change fderiv ℝ (fun y => (1/2:ℂ)*∑ b,∑ c,A b c*
    (((fun z => (energyChart V z b:ℂ))*(fun z => (energyChart V z c:ℂ))) y-
      (if b=c then 1 else 0))) x _=_
  rw [f.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply,smul_eq_mul,e,mul_add,mul_ite,mul_zero,mul_one,
    sum_add_distrib,sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [sym _ (.inr i)]
  rw [sum_comm (f:=fun b c => if b=Sum.inr i then A b c*(energyChart V x c:ℂ) else 0)]
  simp only [sum_ite_eq',Finset.mem_univ,ite_true]
  ring

/-- Read the physical derivative of exactly the tensor in (112). -/
theorem force_diagonal_read {A : Quad} (sym : ∀ a b,A a b=A b a) (i : I) :
    forceDiagonal W (energyAppellTensor W ρ (halfSlots A)) i=forcePair A (prow i) (qrow i) := by
  have e (b : J) : (∫ x : Ph,x.1 i*energyChart W x b ∂ρ)=qrow i b := by
    have h := chart_read_pair hν he hs (qrow i) (Pi.single b 1)
    simp_rw [site_read hν he hs,chart_read_value,single_dotProduct,one_mul,dotProduct_single,mul_one] at h
    exact h
  have m (b : J) : Integrable (fun x : Ph => x.1 i*energyChart W x b) ρ := by
    simp_rw [←site_read hν he hs i]
    exact harmonic_integrable hν unitSpring he hs
      ((chartRead W (qrow i)).hasTemperateGrowth.mul (energy_chart_linear_poly W b).temperate)
  have r (x : Ph) : (x.1 i:ℂ)*(∑ b,A (.inr i) b*(energyChart W x b:ℂ))=
      ∑ b,A (.inr i) b*((x.1 i*energyChart W x b:ℝ):ℂ) := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by rw [Complex.ofReal_mul]; ring
  rw [forceDiagonal,harmonic_two_tensor hν unitSpring he hs]
  simp_rw [force_momentum_row W sym,r]
  have j (b : J) : Integrable (fun x : Ph => A (.inr i) b*((x.1 i*energyChart W x b:ℝ):ℂ)) ρ :=
    (m b).ofReal.const_mul _
  rw [integral_finset_sum univ (fun b _ => j b)]
  simp_rw [integral_const_mul,integral_complex_ofReal,e]
  unfold forcePair cPair
  rw [sum_comm (f:=fun a b => (prow i a:ℂ)*A a b*(qrow i b:ℂ))]
  simp [Pi.single_apply,apply_ite,ite_mul]

end
end SlabHeat3D
