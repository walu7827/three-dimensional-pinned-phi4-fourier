import SlabHeat3D.TrueForceRows
import SlabHeat3D.WickFiltration
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}

local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "G" => gibbs n M ν 1 e
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "cH" => hartreeProfile n M p zero_le_one he s
local notation "A₀" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ

local notation "B₀" => hartreePerturbation cH

def trueForceCost (ν K : ℝ) := 2*forceRealCost ν (forwardCost ν 1^2*K^2)

private theorem force_component {A : A₀} (sym : ∀ i j,A i j=A j i)
    (φ : ℂ →ₗ[ℝ] ℝ) (x : Ph) :
    φ (B₀ (fourthWick W A) x)= -trueForceForm cH (trueForceRows W A φ) x := by
  have l (a : ℝ) (z : ℂ) : φ ((a:ℂ)*z)=a*φ z := by
    simpa only [Complex.real_smul,smul_eq_mul] using φ.map_smul a z
  rw [fourthWick,harmonic_two_tensor p zero_le_one he s,hartreePerturbation,map_sum,
    trueForceForm,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [l,force_momentum_row W sym,map_sum,trueForceRows,chart_read_value,dotProduct]
  have t (j : J) : φ (A (.inr i) j*(energyChart W x j:ℂ))=
      φ (A (.inr i) j)*energyChart W x j := by rw [mul_comm,l,mul_comm]
  simp_rw [t]
  unfold centeredCubic
  ring

/-- R8 (65), first bound as used after R13 (115). Both components
use the same matrix bound. The whole-volume normalization is exact. -/
theorem true_force_power {A : A₀} {K : ℝ} (kp : 0≤K) (h : PairBound A K)
    (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) :
    testPower ν 1 e (B₀ (fourthWick W A))≤trueForceCost ν K := by
  let f := fun φ => trueForceForm cH (trueForceRows W A φ)
  have a (φ) := (physical_temperate_integrable p zero_le_one he
    ((true_force_growth cH (trueForceRows W A φ)).pow 2)).1
  have b (φ) (l : ∀ z, |φ z|≤‖z‖) :=
    true_force_real p he s _ (true_force_row_mass p he s kp h φ l)
      (true_force_mirror_zero p he s odd φ)
  have eq (x : Ph) : ‖B₀ (fourthWick W A) x‖^2=f Complex.reLm x^2+f Complex.imLm x^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change Complex.reLm _*Complex.reLm _+Complex.imLm _*Complex.imLm _=_
    rw [force_component p he s sym,force_component p he s sym]
    simp only [f,←sq,neg_sq]
  unfold testPower
  simp_rw [eq]
  erw [integral_add (a Complex.reLm) (a Complex.imLm)]
  apply (div_le_iff₀ slab_volume_pos).mpr
  refine (add_le_add (b Complex.reLm Complex.abs_re_le_norm)
    (b Complex.imLm Complex.abs_im_le_norm)).trans_eq ?_
  unfold trueForceCost
  ring

/-- The nonlinear difference in the actual detailed balance identity.
Only the fixed trial bound enters the cost. There is no frequency loss. -/
theorem true_force_read (hn : 0<n) {B : ℝ} (hb : 0≤B) (ξ : ℝ)
    {A : A₀} {K : ℝ} (kp : 0≤K) (h : PairBound A K)
    (sym : ∀ i j,A i j=A j i)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j) :
    ‖(e:ℂ)*sourceRead ν 1 e (B*n) ξ (B₀ (fourthWick W A))‖≤
      e*(Real.sqrt B*Real.sqrt (trueForceCost ν K)) := by
  have ht : 0≤B*n := by positivity
  have m : MemLp (B₀ (fourthWick W A)) 2 G :=
    temperate_complex_mem p zero_le_one he (phase_polys_growth
      (hartree_perturbation_degree _ (wick_tensor_mem _ _ _)))
  have t : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left ((source_read_bound p zero_le_one he hn ξ ht m).trans
    (mul_le_mul t (Real.sqrt_le_sqrt (true_force_power p he s kp h sym odd))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) he

end
end SlabHeat3D
