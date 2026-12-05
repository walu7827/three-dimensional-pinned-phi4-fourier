import SlabHeat3D.RecordSiteSource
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
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod ρ (bathLaw M)
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹

/-- The d_ai of (4) is the contraction of the signed momentum row
with column i of the inverse stiffness. -/
theorem record_d_native {a : ℝ} (ha : 0≤a) (i : I) :
    recordD U a i=∑ j,(K⁻¹ i j:ℂ)*instantRecord U a (.inr i) (.inl j) := by
  rw [record_d_pair hν he hs ha,site_record_initial hν he hs]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,record_row_cast]

theorem record_d_integrable (i : I) :
    Integrable (fun a => recordD U a i) positiveTimes := by
  have h : Integrable (fun a => ∑ j,(K⁻¹ i j:ℂ)*instantRecord U a (.inr i) (.inl j))
      positiveTimes :=
    integrable_finset_sum _ fun j _ => (instant_integrable hν he hs _ _).const_mul _
  apply h.congr
  unfold positiveTimes
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact (record_d_native hν he hs (le_of_lt ha) i).symm

theorem record_times_nonneg (t : ℝ) :
    ∀ᵐ z ∂quarticTimes t,0≤z.1 ∧ 0≤z.2.1 ∧ 0≤z.2.2 := by
  unfold quarticTimes outerTimes positiveTimes
  have p : ∀ᵐ a ∂(volume : Measure ℝ).restrict (Set.Ioi 0),0≤a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ h => le_of_lt h
  have q : ∀ᵐ a ∂(volume : Measure ℝ).restrict (Set.Ioc 0 t),0≤a :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1.le
  exact (Measure.quasiMeasurePreserving_fst.ae q).and
    (Measure.quasiMeasurePreserving_snd.ae
      ((Measure.quasiMeasurePreserving_fst.ae p).and (Measure.quasiMeasurePreserving_snd.ae p)))

end
end SlabHeat3D
