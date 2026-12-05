import SlabHeat3D.BareSingleContraction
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

def bareFourthRead (V : Matrix I I ℝ) (p q : J → ℝ) (x : Ph) : ℂ := returnFourth V p q x

theorem bare_read_growth (V : Matrix I I ℝ) (p q : J → ℝ) : TG (bareFourthRead V p q) := by
  apply bare_complex_growth
  exact (record_wick_growth V p q).sub ((Function.HasTemperateGrowth.const _).mul
    (((chartRead V p).hasTemperateGrowth.pow 2).sub (Function.HasTemperateGrowth.const _)))

/-- The last leg is a complex linear combination of real energy rows.
Coefficients include the sign of the corresponding physical observable. -/
def bareRowSum (V : Matrix I I ℝ) (p : I → J → ℝ) (q : J → J → ℝ)
    (A : I → J → ℂ) (x : Ph) := ∑ i,∑ b,A i b*bareFourthRead V (p i) (q b) x

theorem bare_rows_growth (V : Matrix I I ℝ) (p : I → J → ℝ) (q : J → J → ℝ)
    (A : I → J → ℂ) : TG (bareRowSum V p q A) :=
  Function.HasTemperateGrowth.sum fun i _ => Function.HasTemperateGrowth.sum fun b _ =>
    (Function.HasTemperateGrowth.const _).mul (bare_read_growth V (p i) (q b))

theorem bare_expand_sum {α β : Type} [Fintype α] [Fintype β]
    (A : α → β → ℂ) (F : α → β → Ph → ℂ) (G : Ph → ℂ)
    (a : ∀ i j,TG (F i j)) (b : TG G) :
    (∫ x,(∑ i,∑ j,A i j*F i j x)*G x ∂ρ)=
      ∑ i,∑ j,A i j*(∫ x,F i j x*G x ∂ρ) := by
  have c (i j) : Integrable (fun x => A i j*(F i j x*G x)) ρ :=
    (fourth_complex_integrable hν he hs ((a i j).mul b)).const_mul _
  simp only [sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => c i j))]
  simp_rw [integral_finset_sum _ (fun j _ => c _ j),integral_const_mul]

theorem bare_expand_rows (p : I → J → ℝ) (q : J → J → ℝ) (A : I → J → ℂ)
    {G : Ph → ℂ} (g : TG G) :
    (∫ x,bareRowSum W p q A x*G x ∂ρ)=
      ∑ i,∑ b,A i b*(∫ x,bareFourthRead W (p i) (q b) x*G x ∂ρ) :=
  bare_expand_sum hν he hs A (fun i b => bareFourthRead W (p i) (q b)) G
    (fun i b => bare_read_growth W (p i) (q b)) g

/-- Coefficient of the b-th energy leg in aᵀ T(h). -/
def bareReducedRow (A : Sq) (p : J → ℝ) (b : J) : ℂ :=
  ∑ a,(p a:ℂ)*A a b

theorem bare_sym_contract (A : Sq) (ha : ∀ i j,A i j=A j i) (p : J → ℝ) (t : J → ℂ) :
    (1/4:ℂ)*((1/2:ℂ)*∑ a,∑ b,A a b*
      (4*(p a:ℂ)*t b+4*(p b:ℂ)*t a))=∑ b,bareReducedRow A p b*t b := by
  simp only [mul_add,sum_add_distrib,bareReducedRow,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [ha b a]
  ring

end
end SlabHeat3D
