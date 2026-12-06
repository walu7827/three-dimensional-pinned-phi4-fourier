import SlabHeat3D.Return44Parts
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "V" => Phase n M

theorem force44_means (i : S) :
    (∫ x : V,x.1 i ∂H)=0 ∧ (∫ x,centeredCubic C i x ∂H)=0 := by
  let q := energyTestRow U (siteTestRow i)
  have a := record_parts hν he hs q (Function.HasTemperateGrowth.const (1:ℝ))
  have p := WickStep.constant (decodeEnergy U⁻¹ q) 0
  have b := wick_three_transfer hν he hs q (.constant _ 1) p p
  constructor
  · simpa [q,site_read hν he hs] using a
  · simpa only [q,site_read hν he hs,site_record_variance hν he hs,one_mul,integral_zero,
      centeredCubic] using b

theorem force44_appell (loc : Bool → S) (x : V) :
    appellCoefficient H (forceStaticLabels C loc) univ x=
      centeredCubic C (loc true) x*x.1 (loc false) := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  let F := forceStaticLabels C loc
  have m : labelMoment H F=emptyCoefficient := by
    funext b
    have cases_b : b=∅ ∨ b={false} ∨ b={true} ∨ b=Finset.univ := by revert b; decide
    rcases cases_b with rfl|rfl|rfl|rfl
    · simp [labelMoment,emptyCoefficient]
    · simpa [labelMoment,emptyCoefficient,F,forceStaticLabels] using
        (force44_means hν he hs (loc false)).1
    · simpa [labelMoment,emptyCoefficient,F,forceStaticLabels] using
        (force44_means hν he hs (loc true)).2
    · simpa [labelMoment,emptyCoefficient,F,forceStaticLabels,Fintype.prod_bool,mul_comm] using
        force_harmonic_zero hν he hs (loc true) (loc false)
  have a := appell_normalization H F x
  rw [m,subset_product_unit] at a
  simpa [F,labelProduct,forceStaticLabels,Fintype.prod_bool,mul_comm] using congrFun a univ

theorem force44_insert (loc : Bool → S) (l : S) :
    insertedOnce C H (forceStaticLabels C loc) univ l=
      ∫ x,quarticInsertion C l x*(centeredCubic C (loc true) x*x.1 (loc false)) ∂H := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  have g (j : Bool ⊕ (S ⊕ S)) :
      Function.HasTemperateGrowth (withInsertions C (forceStaticLabels C loc) j) := by
    rcases j with a|a|a
    · exact (force_static_test hν he hs loc a).growth
    · exact insertion_growth C a
    · exact insertion_growth C a
  rw [quartic_appell_integral C H _ univ l (fun b => harmonic_integrable hν zero_le_one he hs
    ((insertion_growth C l).mul (label_product_growth g b)))]
  simp_rw [force44_appell hν he hs]

end
end SlabHeat3D.EulerSum
