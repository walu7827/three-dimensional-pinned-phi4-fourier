import SlabHeat3D.ForcePortReversal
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

/-- Squared Hilbert–Schmidt norm of E(t) P_pᵀ Γ in the original
position and momentum coordinates, summing over both faces. -/
def forcePortMass (V : Root) (t : ℝ) :=
  ∑ i : I, (legMass (fun o : BathPort M => qpLeg V t i (heatSite o))+
    legMass (fun o : BathPort M => ppLeg V t i (heatSite o)))

theorem force_port_mass_nonneg (V : Root) (t : ℝ) : 0≤forcePortMass V t :=
  sum_nonneg fun _ _ => add_nonneg (leg_mass_nonneg _) (leg_mass_nonneg _)

/-- R13 after (114). The integrated input costs volume, uniformly
even if the record is extended over the entire positive half-line. -/
theorem force_port_mass_integral :
    IntegrableOn (forcePortMass W) (Ioi 0) ∧
    (∫ t in Ioi 0,forcePortMass W t)≤slabVolume n M*((1/ν^2+1)/2) := by
  let f := fun (i : I) t => legMass (fun o : BathPort M => qpLeg W t i (heatSite o))+
    legMass (fun o : BathPort M => ppLeg W t i (heatSite o))
  have a (i : I) : IntegrableOn (f i) (Ioi 0) ∧
      (∫ t in Ioi 0,f i t)≤(1/ν^2+1)/2 := by
    have q := force_port_row_energy hν he hs (energyPositionRow W⁻¹ i)
    have p := force_port_row_energy hν he hs (prow i)
    have m : legMass (prow i)=1 := by simp [legMass,Pi.single_apply,ite_pow]
    simp only [f,qp_dual,force_pp_input]
    refine ⟨q.1.add p.1,?_⟩
    change (∫ t in Ioi 0,legMass (readPorts (oneCoefficientFlow W t (energyPositionRow W⁻¹ i)))+
      legMass (readPorts (oneCoefficientFlow W t (prow i))))≤_
    rw [integral_add q.1 p.1]
    refine (add_le_add q.2 p.2).trans ?_
    rw [m,←add_div]
    exact div_le_div_of_nonneg_right (add_le_add_left
      (physical_position_length hν unitSpring he hs i) _) (by norm_num)
  have card : (Fintype.card I:ℝ)=slabVolume n M := by
    rw [Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
    push_cast
    rfl
  change IntegrableOn (fun t => ∑ i,f i t) (Ioi 0) ∧
    (∫ t in Ioi 0,∑ i,f i t)≤_
  refine ⟨integrable_finset_sum _ (fun i _ => (a i).1),?_⟩
  rw [integral_finset_sum _ (fun i _ => (a i).1)]
  simpa only [sum_const,card_univ,nsmul_eq_mul,card] using
    sum_le_sum (s:=univ) (fun i _ => (a i).2)

theorem force_port_normalized (T : ℝ) :
    IntegrableOn (fun t => forcePortMass W t/slabVolume n M) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T,forcePortMass W t/slabVolume n M)≤(1/ν^2+1)/2 := by
  have h := force_port_mass_integral (n:=n) (M:=M) hν he hs
  refine ⟨(h.1.mono_set Ioc_subset_Ioi_self).div_const _,?_⟩
  rw [integral_div,div_le_iff₀ slab_volume_pos,mul_comm]
  exact (setIntegral_mono_set h.1 (ae_of_all _ (force_port_mass_nonneg W))
    (Eventually.of_forall Ioc_subset_Ioi_self)).trans h.2

end
end SlabHeat3D
