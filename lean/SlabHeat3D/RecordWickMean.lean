import SlabHeat3D.RecordWickSlice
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

theorem record_two_integrable {t : ℝ} (ht : 0≤t) {f g : Ph → ℝ} (a : TG f) (b : TG g) :
    Integrable (fun z : Ω => f (recordEndpoint U t z)*g z.1) μ := by
  have m {p : Ph → ℝ} (h : TG p) : MemLp p 2 ρ :=
    (memLp_two_iff_integrable_sq (harmonic_integrable hν oneSpring he hs h).aestronglyMeasurable).2
      (harmonic_integrable hν oneSpring he hs (h.pow 2))
  exact ((m a).comp_measurePreserving (record_endpoint_law hν he hs ht)).integrable_mul
    ((m b).comp_measurePreserving measurePreserving_fst)

def recordWick (W : Root) (p q : J → ℝ) (x : Ph) :=
  wickLeft (p ⬝ᵥ p) (chartRead W p x) (chartRead W q x)

theorem record_wick_growth (W : Root) (p q : J → ℝ) : TG (recordWick W p q) :=
  (((chartRead W p).hasTemperateGrowth.pow 3).sub
    ((Function.HasTemperateGrowth.const (3*(p ⬝ᵥ p))).mul
      (chartRead W p).hasTemperateGrowth)).mul (chartRead W q).hasTemperateGrowth

theorem chart_read_pair (p q : J → ℝ) :
    (∫ x,chartRead U p x*chartRead U q x ∂ρ)=p ⬝ᵥ q := by
  simp_rw [chart_read_value]
  exact reference_normal_pair hν oneSpring he hs _ _

/-- Stationarity cancels the centered square in the second derivative. -/
theorem wick_second_mean (p q : J → ℝ) (a b : ℝ) :
    Integrable (fun x => wickSecond (p ⬝ᵥ p) a b (chartRead U p x) (chartRead U q x)) ρ ∧
    (∫ x,wickSecond (p ⬝ᵥ p) a b (chartRead U p x) (chartRead U q x) ∂ρ)=
      6*a^2*(p ⬝ᵥ q) := by
  letI := harmonic_probability (n:=n) (M:=M) hν oneSpring he hs
  have i : Integrable (fun x => chartRead U p x*chartRead U q x) ρ :=
    harmonic_integrable hν oneSpring he hs
      ((chartRead U p).hasTemperateGrowth.mul (chartRead U q).hasTemperateGrowth)
  have j : Integrable (fun x => chartRead U p x^2) ρ :=
    harmonic_integrable hν oneSpring he hs ((chartRead U p).hasTemperateGrowth.pow 2)
  have k : Integrable (fun _ : Ph => p ⬝ᵥ p) ρ := integrable_const _
  have l : Integrable (fun x => chartRead U p x^2-p ⬝ᵥ p) ρ := j.sub k
  refine ⟨(i.const_mul _).add (l.const_mul _),?_⟩
  unfold wickSecond
  rw [integral_add (i.const_mul _) (l.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub j k,integral_const,chart_read_pair hν he hs]
  simp only [pow_two,chart_read_pair hν he hs,probReal_univ,one_smul,sub_self,mul_zero,add_zero]

end
end SlabHeat3D
