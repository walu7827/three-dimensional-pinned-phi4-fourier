import SlabHeat3D.RecordDerivative
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory

/-- The real row of the signed instantaneous quadratic form in native coordinates. -/
def recordRow (W : Root) (a : ℝ) (i : I) (j : J) :=
  (instantRecord W a (.inr i) j).re

theorem record_row_cast (W : Root) (a : ℝ) (i : I) (j : J) :
    (recordRow W a i j:ℂ)=instantRecord W a (.inr i) j := by
  apply Complex.ext
  · rfl
  simp [instantRecord,nativeIntegrand,portPhase,nativePort,Complex.im_sum,
    Complex.mul_im,apply_ite]

theorem record_row_chart (W : Root) (t : ℝ) (i : I) (a : J) :
    instantRecord W t (.inr i) a=
      ∑ b,faceTimeHessian W t (.inr i) b*(chartEntry W b a:ℂ) := by
  have p (o : BathPort M) :
      nativePort W t (.inr i) o=(fullFaceTrace W t (.inr i) o:ℂ) := by
    rw [native_port_chart]
    simp [complexTrace,complexChart,Fintype.sum_sum_type,chartEntry,apply_ite,ite_mul]
  rw [instantRecord,nativeIntegrand]
  simp only [portPhase,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,p,
    faceTimeHessian,signed_ports_pair,sum_mul,native_port_chart W t a,
    complexTrace,complexChart,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun o _ => sum_congr rfl fun b _ => by ring

/-- R1 (4), the momentum derivative of Pᵃ σ, with the same row as R5 (39). -/
theorem record_momentum_native {a : ℝ} (ha : 0≤a) (i : I) (x : Ph) :
    fderiv ℝ (recordSource U a) x (momentumDirection i)=
      ((recordRow U a i ⬝ᵥ energyChart 1 x:ℝ):ℂ) := by
  rw [record_momentum_energy hν he hs ha]
  simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,record_row_cast,
    record_row_chart,energy_chart_sum U,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring

end
end SlabHeat3D
