import SlabHeat3D.PhysicalPacketReplacement
import SlabHeat3D.FejerPolynomial
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

/-- Only values in the physical strip enter the Fejér integral. Clamping
provides a bounded continuous representative even for a test growing outside. -/
private def stripPoint (x : PacketPoint) : PacketPoint := (max 0 (min x.1 1),x.2)

private theorem strip_cont : Continuous stripPoint := by unfold stripPoint; fun_prop

private def scalarMeanData (f : PacketPoint → ℂ) (n : ℕ) : ScalarPolynomialData :=
  ⟨FejerIndex n,inferInstance,fun r =>
    ⟨fejerEntry f r,fejerFreq r.2.1,fejerFreq r.1,fejerFreq r.2.2.1,fejerFreq r.2.2.2⟩⟩

/-- Use one sequence for R12 before (106) and for endpoint evaluation in
R13 (113). No boundary matching of the periodic position variable is needed. -/
theorem strip_polynomials (f : C(PacketPoint,ℂ)) :
    ∃ (T : ℕ → ScalarPolynomialData) (C : ℝ),0≤C ∧
      (∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖f x‖≤C) ∧
      (∀ n x,‖scalarPolynomial (T n).terms x‖≤C) ∧
      (∀ x : PacketPoint,x.1 ∈ Ioo (0:ℝ) 1 →
        Tendsto (fun n => scalarPolynomial (T n).terms x) atTop (𝓝 (f x))) := by
  obtain ⟨G,h⟩ := packet_symbol_bounded f.continuous
  let a := f ∘ stripPoint
  have c : Continuous a := f.continuous.comp strip_cont
  have b (x) : ‖a x‖≤|G| := by
    apply (h (stripPoint x) ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩).trans
    exact le_abs_self _
  have m : AEStronglyMeasurable (fun q => a (framePoint q)) frameLaw :=
    (c.comp (by unfold framePoint; fun_prop : Continuous framePoint)).aestronglyMeasurable
  have e (n x) : scalarPolynomial (scalarMeanData a n).terms x=frameMean a n x := by
    rw [frame_mean_expand b m]
    simp only [scalarPolynomial,scalarMeanData,scalarModeValue,fejerCharacter,mul_assoc]
  refine ⟨scalarMeanData a,|G|,abs_nonneg _,fun x hx => (h x hx).trans (le_abs_self _),
    fun n x => by rw [e]; exact frame_mean_bound b n x,?_⟩
  intro x hx
  have v : stripPoint x=x := by
    simp [stripPoint,min_eq_left hx.2.le,max_eq_right hx.1.le]
  simp_rw [e]
  simpa only [a,Function.comp_apply,v] using
    frame_mean_limit (abs_nonneg G) b m hx c.continuousAt

end
end SlabHeat3D
