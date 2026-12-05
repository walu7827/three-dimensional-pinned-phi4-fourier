import SlabHeat3D.BareHarmonicTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

open scoped ContDiff

/-- The law in (77) and (78), on physical coordinates. -/
def bareSample (ν : ℝ) (z : Z) : Ph := decodeEnergy (bareRoot ν n M)⁻¹ (fun a => z a)

theorem bare_sample_cont (ν : ℝ) : Continuous (bareSample (n:=n) (M:=M) ν) :=
  (decodeEnergy (bareRoot ν n M)⁻¹).toContinuousLinearMap.continuous.comp
    (by fun_prop : Continuous (fun z : Z => fun a => z a))

def bareLaw (ν : ℝ) : Measure Ph := Measure.map (bareSample ν) γ

theorem bare_sample_map (ν : ℝ) :
    MeasurePreserving (bareSample ν) γ (bareLaw ν) :=
  ⟨(bare_sample_cont ν).measurable,rfl⟩

/-- An auxiliary Gaussian chart is used only to reuse the standard
normal integration formulas. The output position uses the bare root. -/
def bareRechart (ν : ℝ) (V : Matrix I I ℝ) : Ph →L[ℝ] Ph :=
  (decodeEnergy (bareRoot ν n M)⁻¹).toContinuousLinearMap.comp (encodePhase V)

theorem bare_rechart_map (ν : ℝ) (s : (3:ℝ)*0<1^4) :
    let V := hartreeEnergyRoot n M zero_lt_one zero_le_one (le_refl (0:ℝ)) s
    MeasurePreserving (bareRechart ν V) (referenceGibbs V) (bareLaw ν) := by
  intro V
  have t := (bare_sample_map (n:=n) (M:=M) ν).comp
    (chart_normal_map zero_lt_one zero_le_one (le_refl (0:ℝ)) s)
  have e : bareRechart ν V=bareSample ν ∘ (fun x => WithLp.toLp 2 (energyChart V x)) := by
    funext x
    simp only [bareRechart,ContinuousLinearMap.comp_apply,encode_chart]
    rfl
  rw [e]
  exact t

theorem bare_integrable (ν : ℝ) {f : Ph → ℂ} (h : TG f) : Integrable f (bareLaw ν) := by
  have s : (3:ℝ)*0<1^4 := by norm_num
  let V := hartreeEnergyRoot n M zero_lt_one zero_le_one (le_refl (0:ℝ)) s
  apply ((bare_rechart_map (n:=n) (M:=M) ν s).integrable_comp h.1.continuous.aestronglyMeasurable).mp
  exact fourth_complex_integrable zero_lt_one (le_refl (0:ℝ)) s
    (h.comp (bareRechart ν V).hasTemperateGrowth)

theorem bare_direction_growth {f : Ph → ℂ} (hf : TG f) (v : Ph) :
    TG (fun x => fderiv ℝ f x v) := by
  have hd : TG (fderiv ℝ f) := by
    refine ⟨hf.1.fderiv_right (m:=∞) (by simp),?_⟩
    intro k
    obtain ⟨l,C,h⟩ := hf.2 (k+1)
    exact ⟨l,C,fun x => (norm_iteratedFDeriv_fderiv (𝕜:=ℝ)).trans_le (h x)⟩
  exact (ContinuousLinearMap.apply ℝ ℂ v).hasTemperateGrowth.comp hd

end
end SlabHeat3D
