import SlabHeat3D.BareRowSum
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
local notation "Sq" => Matrix J J ℂ
local notation "TG" => Function.HasTemperateGrowth
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "ρ" => referenceGibbs W
local notation "D" => decodeEnergy W⁻¹
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

private theorem entry_contract (p r s : J → ℝ) (a b : J) :
    (∫ x,(fourthPair W (unitRow a) (unitRow b) x:ℂ)*
      (bareFourthRead W p p x*bareFourthRead W r s x) ∂ρ)=
      4*(p a:ℂ)*(∫ x,bareFourthRead W p (unitRow b) x*bareFourthRead W r s x ∂ρ)+
      4*(p b:ℂ)*(∫ x,bareFourthRead W p (unitRow a) x*bareFourthRead W r s x ∂ρ) := by
  simp only [bareFourthRead,←Complex.ofReal_mul,integral_complex_ofReal,
    bare_single_contraction hν he hs,dotProduct_single,mul_one]
  push_cast
  rfl

private theorem quadratic_rows (A : Sq) (x : Ph) :
    wickTwo A (energyChart W x)=(1/2:ℂ)*∑ a,∑ b,A a b*(fourthPair W (unitRow a) (unitRow b) x:ℂ) := by
  unfold wickTwo
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp [fourthPair,chart_read_value,single_dotProduct,Pi.single_apply,apply_ite Complex.ofReal,eq_comm]

/-- One site of Q_h D₄, tested against :r³s:. The two symmetric
single contractions absorb exactly the factors 1/2 and 1/4. -/
theorem bare_site_projection (A : Sq) (ha : ∀ i j,A i j=A j i) (p r s : J → ℝ) :
    (∫ x,(1/4:ℂ)*(wickTwo A (energyChart W x)*
      (bareFourthRead W p p x*bareFourthRead W r s x)) ∂ρ)=
      ∑ b,bareReducedRow A p b*
        (∫ x,bareFourthRead W p (unitRow b) x*bareFourthRead W r s x ∂ρ) := by
  have a (i j : J) : TG (fun x => (fourthPair W (unitRow i) (unitRow j) x:ℂ)) :=
    bare_complex_growth (fourth_pair_step hν he hs (unitRow i) (unitRow j) p).growth
  have e := bare_expand_sum hν he hs A
    (fun i j x => (fourthPair W (unitRow i) (unitRow j) x:ℂ))
    (fun x => bareFourthRead W p p x*bareFourthRead W r s x) a
    ((bare_read_growth W p p).mul (bare_read_growth W r s))
  simp_rw [quadratic_rows hν he hs,mul_assoc (1/2:ℂ),integral_const_mul,e,
    entry_contract hν he hs]
  exact bare_sym_contract A ha p _

def bareQQuartic (V : Matrix I I ℝ) (A : Sq) (p : I → J → ℝ) (x : Ph) :=
  ((1/4:ℂ)*∑ i,bareFourthRead V (p i) (p i) x)*wickTwo A (energyChart V x)

private theorem quadratic_growth (V : Matrix I I ℝ) (A : Sq) :
    TG (fun x => wickTwo A (energyChart V x)) := by
  have a (j : J) : TG (fun x => (energyChart V x j:ℂ)) :=
    bare_complex_growth (energyLeg V j).hasTemperateGrowth
  unfold wickTwo
  apply (Function.HasTemperateGrowth.const _).mul
  exact Function.HasTemperateGrowth.sum fun i _ => Function.HasTemperateGrowth.sum fun j _ =>
    (Function.HasTemperateGrowth.const _).mul (((a i).mul (a j)).sub (Function.HasTemperateGrowth.const _))

theorem bare_q_quartic_growth (V : Matrix I I ℝ) (A : Sq) (p : I → J → ℝ) :
    TG (bareQQuartic V A p) := by
  exact ((Function.HasTemperateGrowth.const _).mul (Function.HasTemperateGrowth.sum
    (fun i _ => bare_read_growth V (p i) (p i)))).mul (quadratic_growth V A)

/-- The fourth component is determined here on exactly the Wick tests
which occur after transport. The equality concerns pairings. -/
theorem bare_quartic_projection (A : Sq) (ha : ∀ i j,A i j=A j i) (p : I → J → ℝ)
    (r s : J → ℝ) :
    (∫ x,bareQQuartic W A p x*bareFourthRead W r s x ∂ρ)=
    ∫ x,bareRowSum W p unitRow (fun i => bareReducedRow A (p i)) x*
      bareFourthRead W r s x ∂ρ := by
  let F := fun i x => (1/4:ℂ)*(wickTwo A (energyChart W x)*
    (bareFourthRead W (p i) (p i) x*bareFourthRead W r s x))
  have a (i) : Integrable (F i) ρ := by
    have b := quadratic_growth W A
    exact (fourth_complex_integrable hν he hs (b.mul
      ((bare_read_growth W (p i) (p i)).mul (bare_read_growth W r s)))).const_mul _
  have e (x) : bareQQuartic W A p x*bareFourthRead W r s x=∑ i,F i x := by
    simp only [bareQQuartic,mul_sum,sum_mul,F]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => a i),bare_expand_rows hν he hs _ _ _ (bare_read_growth W r s)]
  exact sum_congr rfl fun i _ => bare_site_projection hν he hs A ha (p i) r s

end
end SlabHeat3D
