import SlabHeat3D.SignedTentPair
import SlabHeat3D.PositionSquareMass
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

def quadraticSlice (W H : Root) (t u : ℝ) :=
  ∫ p,recordTimeWeight t (u,p)*quadraticKernel W H (u,p) ∂outerTimes

theorem quadratic_slice_fold {t u : ℝ} (ht : 0<t) (hu : 0≤u) :
    quadraticSlice U K t u=∑ ij : I × I,
      18*(nativeTwoTime U K⁻¹ u (.inl ij.1) (.inl ij.2))^2*
        (internalFold U ij (t-u)/(4*(t:ℂ))) := by
  let c := fun ij : I × I => 18*(nativeTwoTime U K⁻¹ u (.inl ij.1) (.inl ij.2))^2
  have e (p) : recordTimeWeight t (u,p)*quadraticKernel U K (u,p)=
      ∑ ij : I × I,c ij*signedTentPair U ij.1 ij.2 t u p := by
    rw [quadraticKernel,quadraticSiteSum,mul_sum]
    apply sum_congr rfl; intro ij _
    dsimp only [c,signedTentPair]
    ring
  have i (ij : I × I) : Integrable (fun p => c ij*signedTentPair U ij.1 ij.2 t u p) outerTimes :=
    (signed_tent_integrable hν he hs ij.1 ij.2 ht u).const_mul _
  unfold quadraticSlice
  simp_rw [e]
  rw [integral_finset_sum _ (fun ij _ => i ij)]
  apply sum_congr rfl; intro ij _
  rw [integral_const_mul,signed_tent_fold hν he hs _ _ ht hu]
  rfl

theorem time_quadratic_slice {t : ℝ} (ht : 0<t) :
    timeQuadratic U K t=∫ u in Set.Ioc 0 t,quadraticSlice U K t u := by
  letI : SFinite outerTimes := by unfold outerTimes positiveTimes; infer_instance
  exact integral_prod _ (quadratic_tent_integrable hν he hs ht)

end
end SlabHeat3D
