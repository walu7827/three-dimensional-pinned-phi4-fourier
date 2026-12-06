import SlabHeat3D.Static44Vertex
import SlabHeat3D.Static44Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "V" => Phase n M

/-- Harmonic endpoint of R11 (95). All four legs meet the inserted
vertex. Its coefficient is 4! / 4, before the sign of the Gibbs tilt. -/
theorem static44_insertion (loc : Bool → S) (l : S) :
    insertedOnce C H (forceStaticLabels C loc) univ l=
      6*(K⁻¹ (loc true) l)^3*K⁻¹ l (loc false) := by
  let i := loc true
  let j := loc false
  let w := wickVertex44 C l
  let f := fun x : V => centeredCubic C i x*x.1 j
  have a : (∫ x,w x*(x.1 i^3*x.1 j) ∂H)=24*(K⁻¹ i l)^3*K⁻¹ l j := by
    have h := vertex44_read hν he hs (d:=4) le_rfl ![i,i,i,j] l
    simp only [Fin.prod_univ_four,if_true] at h
    change (∫ x,w x*(x.1 i*x.1 i*x.1 i*x.1 j) ∂H)=
      24*(K⁻¹ i l*K⁻¹ i l*K⁻¹ i l*K⁻¹ j l) at h
    rw [real_green_symmetric (physical_Hartree_posDef hν zero_le_one he hs) l j] at h
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
  have b : (∫ x,w x*(x.1 i*x.1 j) ∂H)=0 := by
    have h := vertex44_read hν he hs (d:=2) (by decide) ![i,j] l
    simp only [Fin.prod_univ_two,if_neg (by decide : (2:ℕ)≠4)] at h
    exact h
  have c : (∫ x,f x ∂H)=0 := force_harmonic_zero hν he hs i j
  have wi := vertex44_growth C l
  have pi := phase_position_temperate i
  have pj := phase_position_temperate j
  have ai : Integrable (fun x => w x*(x.1 i^3*x.1 j)) H :=
    harmonic_integrable hν zero_le_one he hs (wi.mul ((pi.pow 3).mul pj))
  have bi : Integrable (fun x => 3*C i*(w x*(x.1 i*x.1 j))) H :=
    (harmonic_integrable hν zero_le_one he hs (wi.mul (pi.mul pj))).const_mul _
  have ci : Integrable (fun x => 3*C l^2*f x) H :=
    (harmonic_integrable hν zero_le_one he hs ((centered_cubic_growth C i).mul pj)).const_mul _
  have e (x : V) : 4*(quarticInsertion C l x*f x)=
      w x*(x.1 i^3*x.1 j)-3*C i*(w x*(x.1 i*x.1 j))-3*C l^2*f x := by
    unfold w f wickVertex44 centeredCubic quarticInsertion
    ring
  have d := congrArg (fun g : V → ℝ => ∫ x,g x ∂H) (funext e)
  dsimp only at d
  have ab : Integrable (fun x => w x*(x.1 i^3*x.1 j)-3*C i*(w x*(x.1 i*x.1 j))) H := ai.sub bi
  rw [integral_const_mul,integral_sub ab ci,integral_sub ai bi,
    integral_const_mul,integral_const_mul,a,b,c] at d
  rw [force44_insert hν he hs]
  change (∫ x,quarticInsertion C l x*f x ∂H)=6*(K⁻¹ i l)^3*K⁻¹ l j
  linarith only [d]

def cubeGreen44 (B : Root) : Root := Matrix.of fun i j => B i j^3

def forcePath44 (ν ε : ℝ) (c : Field n M) (loc : Bool → S) (t : ℝ) :=
  jointCumulant (staticLaw ν 1 ε c t) (forceStaticLabels c loc) univ

local notation "I₀" => Icc (0:ℝ) 1

theorem static44_slope (loc : Bool → S) :
    derivWithin (forcePath44 ν ε C loc) I₀ 0=
      -ε*(6*(cubeGreen44 K⁻¹*K⁻¹) (loc true) (loc false)) := by
  have z : (0:ℝ) ∈ I₀ := by simp
  have a := hartree_cumulant_variations hν zero_le_one he hs univ
    (univ_nonempty (α:=Bool)) (forceStaticLabels C loc)
    (fun b => (force_static_test hν he hs loc b).growth)
  have d := (a.2.2 0 z).1.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) 0 z)
  dsimp only at d
  rw [a.1] at d
  refine d.trans ?_
  change -ε*(∑ l,insertedOnce C H (forceStaticLabels C loc) univ l)=_
  simp only [static44_insertion hν he hs,Matrix.mul_apply,cubeGreen44,Matrix.of_apply,mul_sum,mul_assoc]

end
end SlabHeat3D.EulerSum
