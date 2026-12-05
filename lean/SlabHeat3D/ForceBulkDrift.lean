import SlabHeat3D.ForceDiagonalRead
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

theorem force_pair_transport (V : Root) (A : Quad) (v w : J → ℝ) (t : ℝ) :
    forcePair (transportedHessian V A t) v w=
      forcePair A (oneStateFlow V t v) (oneStateFlow V t w) := by
  have e (u : J → ℝ) (a : J) : (oneStateFlow V t u a:ℂ)=
      ∑ b,(u b:ℂ)*energyColumn V t b a := by
    have h := coefficient_state_flow_duality V (Pi.single a 1) u t
    rw [single_dotProduct,one_mul,dotProduct_comm] at h
    rw [←h]
    simp only [dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,energyColumn,coefficientEntry]
  unfold forcePair
  simp_rw [e]
  exact (pair_expand A _ _ _ _).symm

theorem force_position_flow (i : I) (t : ℝ) :
    HasDerivAt (fun a => oneStateFlow W a (qrow i)) (-(oneStateFlow W t (prow i))) t := by
  let A := (energyDriftMatrix W).mulVecLin.toContinuousLinearMap
  have h : HasDerivAt (fun a => oneStateFlow W a (qrow i))
      (oneStateFlow W t (energyDriftMatrix W *ᵥ qrow i)) t := by
    simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
      (hasDerivAt_exp_smul_const A t).clm_apply (hasDerivAt_const t (qrow i))
  rwa [position_row_drift hν he hs,map_neg] at h

/-- The adjoint drift on the two position legs of the transported
matrix gives the two equal momentum contractions in R13 §3. -/
theorem force_bulk_deriv {A : Quad} (sym : ∀ a b,A a b=A b a) (i : I) (t : ℝ) :
    HasDerivAt (fun s => forcePair (transportedHessian W A s) (qrow i) (qrow i))
      (-2*forcePair (transportedHessian W A t) (prow i) (qrow i)) t := by
  simp_rw [force_pair_transport]
  let v := fun s => oneStateFlow W s (qrow i)
  let p := oneStateFlow W t (prow i)
  have d (a : J) : HasDerivAt (fun s => (v s a:ℂ)) (-(p a:ℂ)) t := by
    have h := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ) a).hasFDerivAt.comp_hasDerivAt
      t (force_position_flow hν he hs i t)
    simpa using h.ofReal_comp
  have h := HasDerivAt.fun_sum (u:=univ) (fun a _ =>
    HasDerivAt.fun_sum (u:=univ) (fun b _ => ((d a).mul_const (A a b)).mul (d b)))
  apply h.congr_deriv
  change (∑ a,∑ b,(-(p a:ℂ)*A a b*(v t b:ℂ)+(v t a:ℂ)*A a b*(-(p b:ℂ))))=
    -2*forcePair A p (v t)
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun a b => (v t a:ℂ)*A a b*(-(p b:ℂ)))]
  simp only [forcePair,cPair,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [sym b a]; ring

theorem force_pair_continuous (V : Root) (A : Quad) (v w : J → ℝ) :
    Continuous (fun t => forcePair (transportedHessian V A t) v w) := by
  have h := transport_cont V A
  unfold forcePair cPair
  fun_prop

end
end SlabHeat3D
