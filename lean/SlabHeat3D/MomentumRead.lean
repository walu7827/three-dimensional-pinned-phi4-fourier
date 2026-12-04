import SlabHeat3D.InitialFlow
import SlabHeat3D.MeanWindow
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "R" => ThermalRecord n M T
local notation "Ω" => PreparedSample n M
variable {ν g ε : ℝ}

def sampleD (b : I) (F : Ω → ℝ) (z : Ω) :=
  momentumD b (fun x => F (x,z.2)) z.1

def terminalP (ν g ε t : ℝ) (d : I) (z : Ω) := (microPath ν g ε 0 z t).2 d

def momentumJ (ν g ε t : ℝ) (d b : I) := sampleD b (terminalP ν g ε t d)
def momentumZ (ν g ε t : ℝ) (d b : I) := sampleD b (momentumJ ν g ε t d b)

theorem momentum_smoothD {f : Phase n M → ℝ} (h : ContDiff ℝ ∞ f) (b : I) :
    ContDiff ℝ ∞ (momentumD b f) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem sampleD_measurable {F : Ω → ℝ} (m : Measurable F)
    (c : ∀ w, ContDiff ℝ ∞ (fun x => F (x,w))) (b : I) : Measurable (sampleD b F) := by
  let a := fun k : ℕ => 1/((k:ℝ)+1)
  have ha : Tendsto a atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun k => show 0<a k by unfold a; positivity)⟩
  let q := fun k (z : Ω) => (a k)⁻¹*(F (z.1+a k • momentumDirection b,z.2)-F z)
  have mq (k) : Measurable (q k) :=
    measurable_const.mul ((m.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)).sub m)
  apply measurable_of_tendsto_metrizable' atTop mq
  apply tendsto_pi_nhds.mpr
  intro z
  have d : HasDerivAt (fun r : ℝ => F (z.1+r • momentumDirection b,z.2)) (sampleD b F z) 0 :=
    (((c z.2).differentiable (by simp)) z.1).hasFDerivAt.hasLineDerivAt (momentumDirection b)
  simpa only [zero_add,zero_smul,add_zero,Prod.mk.eta,smul_eq_mul,Function.comp_def,q]
    using d.tendsto_slope_zero_right.comp ha

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

include hν hg he in
theorem momentum_read_smooth (t : H) (w : BathSample M) (d : I) :
    ContDiff ℝ ∞ (fun x => terminalP ν g ε t d (x,w)) := by
  let L : R →L[ℝ] ℝ := (siteP d).comp (ContinuousMap.evalCLM ℝ t)
  have c : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff _
  exact c.comp (initial_flow_smooth hν hg he T w)

theorem momentum_read_derivatives (t : H) (z : Ω) (d b : I) :
    momentumJ ν g ε t d b z=(firstInitial hν hg he T z.2 (momentumDirection b) z.1 t).2 d ∧
    momentumZ ν g ε t d b z=(secondInitial hν hg he T z.2 (momentumDirection b) z.1 t).2 d := by
  let L : R →L[ℝ] ℝ := (siteP d).comp (ContinuousMap.evalCLM ℝ t)
  let v := momentumDirection b
  have a (x : Phase n M) : momentumJ ν g ε t d b (x,z.2)=L (firstInitial hν hg he T z.2 v x) :=
    DFunLike.congr_fun (L.hasFDerivAt.comp x
      (((initial_flow_smooth (n:=n) hν hg he T z.2).differentiable (by simp)) x).hasFDerivAt).fderiv v
  refine ⟨a z.1,?_⟩
  change fderiv ℝ (fun x => momentumJ ν g ε t d b (x,z.2)) z.1 v=_
  rw [funext a]
  exact DFunLike.congr_fun (L.hasFDerivAt.comp z.1
    (((first_initial_smooth (T:=T) hν hg he z.2 v).differentiable (by simp)) z.1).hasFDerivAt).fderiv v


end
end SlabHeat3D
