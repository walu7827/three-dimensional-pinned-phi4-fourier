import SlabHeat3D.Variance44Physical
import SlabHeat3D.Return42Inputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "H" => referenceGibbs U

local notation "Quad" => J → J → ℂ

theorem native44_measurable (W : Root) {A : ℝ → Quad}
    (m : ∀ i j,Measurable (fun η => A η i j)) (j : Fin 4) (i : S) (b : J) :
    Measurable (fun z : ℝ × ℝ => native44 W (A z.1) z.2 j i b) := by
  have a : Continuous (fun t => oneCoefficientFlow W t (energyPositionRow W⁻¹ i)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (one_coefficient_flow_derivative W _ t).continuousAt
  have c := coefficient_cont W
  unfold native44 Matrix.vecMul dotProduct
  apply Finset.measurable_fun_sum
  intro l _
  apply Measurable.mul _ measurable_const
  fin_cases j
  · exact ((Complex.continuous_ofReal.comp ((continuous_apply l).comp a)).measurable.comp measurable_snd)
  · exact ((Complex.continuous_ofReal.comp ((continuous_apply l).comp a)).measurable.comp measurable_snd)
  · exact ((Complex.continuous_ofReal.comp ((continuous_apply l).comp a)).measurable.comp measurable_snd)
  · change Measurable (fun z : ℝ × ℝ => flowedMomentumRow W (A z.1) z.2 i l)
    exact Finset.measurable_fun_sum _ fun d _ =>
      (((Complex.continuous_ofReal.comp (c l d)).measurable.comp measurable_snd)).mul
        ((m _ _).comp measurable_fst)

theorem integrated44_measurable {A : ℝ → Quad} (m : ∀ i j,Measurable (fun η => A η i j))
    (T : ℝ) (b : Fin 4 → J) :
    Measurable (fun η => integrated44 U (A η) T (η/n) b) := by
  have r := native44_measurable U m
  have h : Measurable (fun z : ℝ × ℝ =>
      portPhase (z.1/n) z.2*slots44 U (A z.1) z.2 (complexChart U⁻¹) b) := by
    simp only [slots44,Pi.smul_apply,smul_eq_mul,sum_apply,graph44_tensor p a s,
      contraction44,Matrix.vecMul,dotProduct,portPhase]
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 T))).measurable

theorem read44_measurable {A : ℝ → Quad} (m : ∀ i j,Measurable (fun η => A η i j))
    (hn : 0<n) {T : ℝ} (ht : 0≤T) :
    Measurable (fun η => read44 U ν ε T (η/n) (A η)) := by
  have e (η) : read44 U ν ε T (η/n) (A η)=
      ∑ b,integrated44 U (A η) T (η/n) b*sourceRead ν 1 ε T (η/n)
        (fun x => (energyAppell U H b x:ℂ)) :=
    (source44_full p a s _ hn ht _).trans
      (wick_read_sum p a s (show 4≤6 by decide) (oscillatory_reads p a hn ht _) _)
  simp_rw [e]
  exact Finset.measurable_fun_sum _ fun b _ => (integrated44_measurable p a s m T b).mul
    (fixed42_measurable p a T (phase_polys_growth (wick_label_poly p a s b)).1.continuous)

end
end SlabHeat3D.EulerSum
