import SlabHeat3D.SourceMomentum
import SlabHeat3D.MomentumCorrelation
import SlabHeat3D.FaceQuadraticInput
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
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Mat" => Matrix I I ℝ
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "G" => gibbs n M ν 1 ε

include hν he

private theorem read_port (V : Mat) (H : Quad) (i : I) :
    let f := fun x : Ph => ((x.2 i^2-1:ℝ):ℂ)*wickTwo H (energyChart V x)
    Integrable f G ∧ (∫ x,f x ∂G)=H (.inr i) (.inr i) := by
  intro f
  let A := fun a b x => (x.2 i^2-1)*centeredEntry V a b x
  let D := fun a b x => H a b*(A a b x:ℂ)
  have j (a b) : Integrable (A a b) G := by
    have v : TG (centeredEntry V a b) := ((energyLeg V a).hasTemperateGrowth.mul
      (energyLeg V b).hasTemperateGrowth).sub (Function.HasTemperateGrowth.const _)
    exact (physical_temperate_integrable hν unitSpring he
      ((((phase_momentum_temperate i).pow 2).sub (Function.HasTemperateGrowth.const 1)).mul v)).1
  have d (a b) : Integrable (D a b) G := (j a b).ofReal.const_mul _
  have e : f=fun x => (1/2:ℂ)*∑ a,∑ b,D a b x := by
    funext x
    unfold f wickTwo
    rw [mul_left_comm]
    congr 1
    simp only [mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    simp only [D,A,centeredEntry,Complex.ofReal_mul,Complex.ofReal_sub,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero]
    ring
  rw [e]
  have r (a) := integrable_finset_sum univ (fun b _ => d a b)
  refine ⟨(integrable_finset_sum univ (fun a _ => r a)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun a _ => r a)]
  have v (a b) : (∫ x,D a b x ∂G)=
      H a b*(2*(if a=.inr i then 1 else 0)*(if b=.inr i then 1 else 0)) := by
    unfold D A
    rw [integral_const_mul,integral_complex_ofReal,source_momentum_entry hν he]
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,apply_ite Complex.ofReal,
      Complex.ofReal_zero,Complex.ofReal_one]
  have t (a) : (∫ x,∑ b,D a b x ∂G)=∑ b,H a b*
      (2*(if a=.inr i then 1 else 0)*(if b=.inr i then 1 else 0)) := by
    rw [integral_finset_sum _ (fun b _ => d a b)]
    exact sum_congr rfl fun b _ => v a b
  simp only [t]
  simp [mul_ite]
  ring

/-- In the actual Gibbs law σ reads only the signed momentum diagonal,
exactly as in the harmonic law. Both factors 1/2 are included. -/
theorem source_gibbs_read (V : Mat) (H : Quad) :
    let f := fun x : Ph => (sigma x.2:ℂ)*wickTwo H (energyChart V x)
    Integrable f G ∧ (∫ x,f x ∂G)=(1/2:ℂ)*∑ o : BathPort M,faceSign o*H (portLeg n o) (portLeg n o) := by
  intro f
  let D := fun (o : BathPort M) (x : Ph) =>
    faceSign o*(((x.2 (heatSite o)^2-1:ℝ):ℂ)*wickTwo H (energyChart V x))
  have j (o) : Integrable (D o) G := (read_port hν he V H (heatSite o)).1.const_mul _
  have e : f=fun x => (1/2:ℂ)*∑ o,D o x := by
    funext x
    have u := congrArg Complex.ofReal (parity_centered x.2)
    rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ofNat] at u
    have p (o : BathPort M) : faceSign o=(bathParity o:ℂ) := by cases h : o.1 <;> simp [faceSign,bathParity,h]
    simp only [D,p,←mul_assoc,←sum_mul,←Complex.ofReal_mul,u,f]
    ring
  rw [e]
  refine ⟨(integrable_finset_sum univ (fun o _ => j o)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun o _ => j o)]
  congr 1
  apply sum_congr rfl
  intro o _
  unfold D
  rw [integral_const_mul,(read_port hν he V H (heatSite o)).2]
  rfl

end
end SlabHeat3D
