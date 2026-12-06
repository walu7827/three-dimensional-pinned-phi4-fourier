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
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "V" => Phase n M

def wickVertex44 (c : Field n M) (l : S) (x : V) :=
  x.1 l^4-6*c l*x.1 l^2+3*c l^2

theorem vertex44_growth (c : Field n M) (l : S) :
    Function.HasTemperateGrowth (wickVertex44 c l) := by
  have p := phase_position_temperate l
  exact ((p.pow 4).sub ((Function.HasTemperateGrowth.const _).mul (p.pow 2))).add (.const _)

theorem green44_leg (i l : S) : siteLeg i (harmonicVector U (siteLeg l))=K⁻¹ i l := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  have a := harmonic_linear_parts hν zero_le_one he hs (siteLeg l) (siteLeg i).hasTemperateGrowth
  simp_rw [(siteLeg i).fderiv,integral_const,probReal_univ,one_smul] at a
  rw [←a]
  have e := chart_read_pair hν he hs (energyTestRow U (siteTestRow i)) (energyTestRow U (siteTestRow l))
  simp_rw [site_read hν he hs,site_record_initial hν he hs] at e
  simpa [siteTestRow,Pi.single_apply,mul_ite,site_leg_apply] using e

/-- The harmonic Wick vertex paired with an ordinary product of at
most four labelled positions. Restoring the moments of the other
labels leaves only the full four-leg term. Repeated sites are allowed. -/
theorem vertex44_read {d : ℕ} (hd : d≤4) (p : Fin d → S) (l : S) :
    (∫ x,wickVertex44 C l x*(∏ j,x.1 (p j)) ∂H)=
      if d=4 then 24*∏ j,K⁻¹ (p j) l else 0 := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  let F := fun j => siteLeg (p j)
  let Y := fun j x => F j x
  let A := appellCoefficient H Y
  let m := labelMoment H Y
  have e (x : V) : (∏ j,x.1 (p j))=∑ b ∈ (univ : Finset (Fin d)).powerset,A b x*m (univ\b) :=
    by simpa only [A,m,subsetProduct,labelProduct,Y,F,site_leg_apply] using
        (congrFun (appell_normalization H Y x) univ).symm
  have v (b : Finset (Fin d)) :
      (∫ x,wickVertex44 C l x*A b x ∂H)=
        if b.card=4 then 24*∏ j ∈ b,K⁻¹ (p j) l else 0 := by
    have a := congrFun (harmonic_test_wick_four hν zero_le_one he hs F (siteLeg l) (C l)
      (harmonic_site_variance hν zero_le_one he hs l)) b
    simp only [harmonicTest,site_leg_apply] at a
    change (∫ x,wickVertex44 C l x*A b x ∂H)=connectedLegs
      (fun j => siteLeg (p j) (harmonicVector U (siteLeg l))) 4 b at a
    rw [a]
    norm_num [connectedLegs,green44_leg hν he hs,Nat.factorial]
  simp_rw [e,mul_sum,←mul_assoc]
  have it (b) : Integrable (fun x => wickVertex44 C l x*A b x*m (univ\b)) H :=
    (harmonic_integrable hν zero_le_one he hs
      ((vertex44_growth C l).mul (linear_appell_growth F H b))).mul_const _
  rw [integral_finset_sum _ (fun b _ => it b)]
  simp_rw [integral_mul_const,v]
  rw [sum_eq_single (Finset.univ : Finset (Fin d))]
  · simp [m,labelMoment]
  · intro b _ ne
    have q : b.card<4 := lt_of_lt_of_le
      (by simpa using Finset.card_lt_card (ssubset_univ_iff.mpr ne) : b.card<d) hd
    simp [q.ne]
  · simp

end
end SlabHeat3D.EulerSum
