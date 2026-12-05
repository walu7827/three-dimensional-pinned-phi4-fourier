import SlabHeat3D.PhaseAverage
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
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)

theorem native_face_measurable (a b : J) : Measurable (fun ξ => nativeFace U ξ a b) := by
  have c (j : J) (o : BathPort M) : Continuous (fun t => nativePort U t j o) := by
    have h : Continuous (fun t => hartreeState U U⁻¹ t (nativeColumn j)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (physical_hartree_state_derivative hν oneSpring he hs (nativeColumn j) t).continuousAt
    exact Complex.continuous_ofReal.comp ((continuous_apply (heatSite o)).comp h.snd)
  have d : Continuous (fun t => ∑ o : BathPort M,
      nativePort U t a o*(if o.1 then -1 else 1)*nativePort U t b o) :=
    continuous_finset_sum _ fun o _ => ((c a o).mul continuous_const).mul (c b o)
  apply measurable_slice
  exact (show Continuous (fun z : ℝ × ℝ => portPhase z.1 z.2) by
    unfold portPhase; fun_prop).measurable.mul (d.measurable.comp measurable_snd)

variable {X : Type*} [MeasurableSpace X]

theorem contraction_measurable (C P : X → Mat)
    (c : ∀ i j,Measurable (fun x => C x i j)) (p : ∀ i j,Measurable (fun x => P x i j)) :
    Measurable (fun x => signedContraction (C x) (P x)) := by
  have a (s : Bool) (i j : J) : Measurable (fun x => (if s then P x else 1) i j) := by
    cases s
    · exact measurable_const
    · exact p i j
  have b (s : Bool) (i j : J) :
      Measurable (fun x => (if s then reverseColumns (P x) else 1) i j) := by
    cases s
    · exact measurable_const
    · exact (p i j).mul measurable_const
  have r (s t : Bool) (z : I × I) : Measurable (fun x => recordBracket (C x) (P x) s t z) := by
    simp_rw [record_bracket_entry]
    exact Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
      (((a s _ _).mul (c _ _)).mul (b t _ _))
  simp_rw [signed_contraction_formula]
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun z _ =>
    ((measurable_const.mul ((r false false z).pow_const 3)).mul (r true true z)).add
      (((measurable_const.mul ((r false false z).pow_const 2)).mul (r false true z)).mul
        (r true false z))

def recordInner (W H : Root) (t l : ℝ) :=
  ∫ u in (0:ℝ)..t,portPhase (l/t) u*signedContraction (nativeTwoTime W H⁻¹ u) (nativeFace W (l/t))

def periodicInner (ν : ℝ) (W : Root) (T t l : ℝ) :=
  ∫ u in (0:ℝ)..T,signedContraction (periodicTwoTime ν u) (nativeFace W (l/t))

theorem record_inner_measurable : Measurable (Function.uncurry (recordInner U K)) := by
  unfold Function.uncurry recordInner
  apply measurable_moving measurable_const measurable_fst
  have a : Measurable (fun z : (ℝ × ℝ) × ℝ => portPhase (z.1.2/z.1.1) z.2) := by
    unfold portPhase
    fun_prop
  apply a.mul
  apply contraction_measurable
  · intro i j
    simp_rw [native_short_cov hν he hs]
    exact (short_cov_continuous _ _ i j).measurable.comp measurable_snd
  · intro i j
    exact (native_face_measurable hν he hs i j).comp
      ((measurable_snd.comp measurable_fst).div (measurable_fst.comp measurable_fst))

theorem periodic_inner_measurable (T : ℝ) :
    Measurable (Function.uncurry (periodicInner ν U T)) := by
  unfold Function.uncurry periodicInner
  apply measurable_moving measurable_const measurable_const
  apply contraction_measurable
  · intro i j
    exact (short_cov_continuous B 0 i j).measurable.comp measurable_snd
  · intro i j
    exact (native_face_measurable hν he hs i j).comp
      ((measurable_snd.comp measurable_fst).div (measurable_fst.comp measurable_fst))

end
end SlabHeat3D
