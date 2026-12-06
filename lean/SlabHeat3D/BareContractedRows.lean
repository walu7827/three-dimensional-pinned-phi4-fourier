import SlabHeat3D.BareQuarticProjection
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

def bareComplexLeg (p : J → ℝ) : J → ℂ := fun b => p b

def bareMixedRow (q : J → J → ℝ) (A : J → ℂ) :=
  ∑ b,A b • bareComplexLeg (q b)

/-- R9 (79) before estimates. The four lines are bilinear. In particular
the last two factors of the 18 term use different special rows. -/
def bareRowKernel (p v r s : J → ℂ) :=
  6*(p ⬝ᵥ r)^3*(v ⬝ᵥ s)+18*(p ⬝ᵥ r)^2*(v ⬝ᵥ r)*(p ⬝ᵥ s)

theorem bare_mix_kernel (p r : J → ℝ) (q s : J → J → ℝ) (A B : J → ℂ) :
    (∑ b,A b*∑ c,B c*(bareTwoContractions p (q b) r (s c):ℂ))=
      bareRowKernel (bareComplexLeg p) (bareMixedRow q A) (bareComplexLeg r) (bareMixedRow s B) := by
  have e (v w : J → ℝ) : bareComplexLeg v ⬝ᵥ bareComplexLeg w=((v ⬝ᵥ w:ℝ):ℂ) := by
    simp only [dotProduct,bareComplexLeg,Complex.ofReal_sum,Complex.ofReal_mul]
  unfold bareRowKernel bareMixedRow
  simp only [sum_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,smul_eq_mul,e,
    sum_mul,mul_sum,←sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  unfold bareTwoContractions
  push_cast
  ring

def bareKernelSum (p : I → J → ℝ) (q : J → J → ℝ) (A : I → J → ℂ)
    (r : I → J → ℝ) (s : J → J → ℝ) (B : I → J → ℂ) :=
  ∑ i,∑ l,bareRowKernel (bareComplexLeg (p i)) (bareMixedRow q (A i))
    (bareComplexLeg (r l)) (bareMixedRow s (B l))

theorem bare_contract_rows (p : I → J → ℝ) (q : J → J → ℝ) (A : I → J → ℂ)
    (r : I → J → ℝ) (s : J → J → ℝ) (B : I → J → ℂ) :
    (∫ x,bareRowSum W p q A x*bareRowSum W r s B x ∂ρ)=bareKernelSum p q A r s B := by
  have t (v w : J → ℝ) :
      (∫ x,bareFourthRead W v w x*bareRowSum W r s B x ∂ρ)=
      ∑ l,∑ c,B l c*(bareTwoContractions v w (r l) (s c):ℂ) := by
    simp_rw [mul_comm (bareFourthRead W v w _) (bareRowSum W r s B _)]
    rw [bare_expand_rows hν he hs _ _ _ (bare_read_growth W v w)]
    simp_rw [mul_comm (bareFourthRead W (r _) (s _) _) (bareFourthRead W v w _)]
    simp only [bareFourthRead,←Complex.ofReal_mul,integral_complex_ofReal,bare_fourth_contractions hν he hs]
  rw [bare_expand_rows hν he hs _ _ _ (bare_rows_growth W r s B)]
  unfold bareKernelSum
  apply sum_congr rfl
  intro i _
  simp_rw [t,←bare_mix_kernel]
  simp only [mul_sum]
  rw [sum_comm]

theorem bare_project_rows (H : Sq) (h : ∀ i j,H i j=H j i) (p : I → J → ℝ)
    (r : I → J → ℝ) (s : J → J → ℝ) (B : I → J → ℂ) :
    (∫ x,bareQQuartic W H p x*bareRowSum W r s B x ∂ρ)=
    ∫ x,bareRowSum W p unitRow (fun i => bareReducedRow H (p i)) x*bareRowSum W r s B x ∂ρ := by
  simp_rw [mul_comm _ (bareRowSum W r s B _)]
  rw [bare_expand_rows hν he hs _ _ _ (bare_q_quartic_growth W H p),
    bare_expand_rows hν he hs _ _ _ (bare_rows_growth W _ _ _)]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro c _
  simp_rw [mul_comm (bareFourthRead W (r l) (s c) _),bare_quartic_projection hν he hs H h]

end
end SlabHeat3D
