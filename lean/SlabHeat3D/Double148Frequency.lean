import SlabHeat3D.Double148Read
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
local notation "Mat" => Matrix J J ℂ

local notation "Six" => Fin 6 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

local notation "Quad" => J → J → ℂ

theorem rawMeas148 (V : Root) {A : ℝ → Quad} (m : ∀ i j,Measurable (fun η => A η i j))
    (L T : ℝ) (u : Six) :
    Measurable (fun η : ℝ => raw148 V (Matrix.of (A η)) L T (η/n) u) := by
  have f (v : Fin 4) (i : S) (b : J) :
      Measurable (fun z : ℝ × ℝ => fourLabelRows V (A z.1) z.2 i v b) := by
    have c := coefficient_cont V
    have h : Measurable (fun z : ℝ × ℝ => fourLabelRows V 0 z.2 i 0 b) :=
      (row148_cont V (0 : Mat) i 0 b).measurable.comp measurable_snd
    fin_cases v
    · exact h
    · exact h
    · exact h
    · exact Finset.measurable_fun_sum _ fun d _ =>
        ((Complex.continuous_ofReal.comp (c b d)).measurable.comp measurable_snd).mul
          ((m _ _).comp measurable_fst)
  have e : Measurable (fun z : ℝ × ℝ => portPhase (z.1/n) z.2*labelledSixth V (A z.1) z.2 u) := by
    simp only [labelledSixth,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,attachThree,attachLeg,
      rowTensor,Fin.prod_univ_three,portPhase]
    fun_prop
  exact (e.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc L T))).measurable

theorem doubleMeas148 (hn : 0<n) {T : ℝ} (ht : 0≤T) (L : ℝ)
    {A : ℝ → Quad} (m : ∀ i j,Measurable (fun η => A η i j)) :
    Measurable (fun η : ℝ => doubleRead148 U ν ε L T (η/n) (A η)) := by
  simp_rw [doubleRead148_sum p a s hn ht]
  refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul ?_
    (fixed42_measurable p a T (Complex.continuous_ofReal.comp (energy_appell_growth U G b).1.continuous))
  unfold collect148
  refine Finset.measurable_fun_sum _ fun t _ => Finset.measurable_fun_sum _ fun u _ => ?_
  by_cases h : u ∘ retain148 t=b
  · simp only [h,if_true]
    exact measurable_const.mul (rawMeas148 U m L T u)
  · simp only [h,if_false]
    exact measurable_const

end
end SlabHeat3D.EulerSum
