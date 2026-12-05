import SlabHeat3D.CenteredRead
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
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹
local notation "qrow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

theorem position_row_entries (W : Root) (i : I) (j : J) :
    energyTestRow W (siteTestRow i) j=chartEntry W⁻¹ (.inl i) j := by
  simp [energyTestRow,siteTestRow,Pi.single_apply,ite_mul]

theorem position_row_drift (i : I) :
    energyDriftMatrix U *ᵥ qrow i= -prow i := by
  have h := physical_energy_root_inverse (n:=n) (M:=M) hν oneSpring he hs
  have e (j : I) : U⁻¹ i j=U⁻¹ j i :=
    congrArg (fun A : Root => A j i) h.2.2
  rw [energy_drift_matrix_action]
  funext k
  cases k with
  | inl j => simp [energyLinearDrift,position_row_entries,chartEntry,mulVec,dotProduct]
  | inr j =>
    have a : (∑ k,U j k*U⁻¹ i k)=(if j=i then 1 else 0) := by
      simp_rw [e]
      exact (congrArg (fun A : Root => A j i) h.2.1).trans Matrix.one_apply
    simp [energyLinearDrift,position_row_entries,chartEntry,mulVec,dotProduct,a,Pi.single_apply]

theorem position_row_momentum (i : I) : qrow i ⬝ᵥ prow i=0 := by
  simp [dotProduct_single,position_row_entries,chartEntry]

theorem position_port_derivative (i : I) (o : BathPort M) (t : ℝ) :
    HasDerivAt (fun a => readPorts (oneStateFlow U a (qrow i)) o)
      (-readPorts (oneStateFlow U t (prow i)) o) t := by
  let A := (energyDriftMatrix U).mulVecLin.toContinuousLinearMap
  have h : HasDerivAt (fun a => oneStateFlow U a (qrow i))
      (oneStateFlow U t (energyDriftMatrix U *ᵥ qrow i)) t := by
    simpa only [map_zero,add_zero,ContinuousLinearMap.mul_apply] using
      (hasDerivAt_exp_smul_const A t).clm_apply (hasDerivAt_const t (qrow i))
  rw [position_row_drift hν he hs,map_neg] at h
  exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J => ℝ)
    (.inr (heatSite o))).hasFDerivAt.comp_hasDerivAt t h

end
end SlabHeat3D
