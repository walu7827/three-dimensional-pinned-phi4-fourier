import SlabHeat3D.ClockTesting
import SlabHeat3D.TrialDynkin
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
local notation "R" => trueSource (n:=n) (M:=M) ν g ε
local notation "V" => slabVolume n M
local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "K" => clockPair (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn
local notation "H" => Lp ℂ 2 G
local notation "Y" => sourceVector (M:=M) hν hg he hn
local notation "L" => sourceFunctional (M:=M) hν hg he hn
local notation "S" => (fun x : Phase n M => sigma (Prod.snd x))
local notation "gen" => generator ν g ε 0
open Function

omit hν hg he hn in
theorem reversed_source_even (x : Phase n M) : sigma (momentumReverse x).2=sigma x.2 := by
  simp [momentumReverse,sigma]

omit hn in
theorem true_source_zero : R 0=S := by
  funext x
  simp [trueSource,equilibriumTransition,microPath,preparedState_zero hν hg he]

theorem physical_source_mem : MemLp S 2 G := by
  rw [←true_source_zero hν hg he]
  exact true_source_l2 hν hg he hn 0

theorem reverse_endpoints {t : ℝ} (ht : 0≤t) :
    IdentDistrib (fun z : Ω => (z.1,X z t)) (fun z => (momentumReverse (X z t),momentumReverse z.1))
      μ₀ μ₀ := by
  let e := fun z : Ω => (z.1,X z t)
  let r := fun z : Ω => (momentumReverse (X z t),momentumReverse z.1)
  rcases ht.eq_or_lt with a|a
  · subst t
    let p : MeasurePreserving (Prod.fst : Ω → Phase n M) μ₀ G := measurePreserving_fst
    let k := (momentumReverse_gibbs ν g ε).comp p
    have l : IdentDistrib (Prod.fst : Ω → Phase n M) (momentumReverse ∘ Prod.fst) μ₀ μ₀ :=
      ⟨p.measurable.aemeasurable,k.measurable.aemeasurable,p.map_eq.trans k.map_eq.symm⟩
    simpa only [comp_def,microPath,Real.toNNReal_zero,preparedState_zero hν hg he] using
      l.comp (measurable_id.prodMk measurable_id)
  let T : ℝ≥0 := ⟨t,ht⟩
  let W := equilibriumPath (n:=n) (M:=M) hν hg he T
  have l : IdentDistrib W (pathReverse ∘ W) μ₀ μ₀ :=
    ⟨(equilibriumPath_measurable hν hg he).aemeasurable,
      (pathReverse_measurable.comp (equilibriumPath_measurable hν hg he)).aemeasurable,
      equilibrium_path_reversal hν hg he hn (T:=T) a⟩
  let v := fun p : C(Set.Icc (0:ℝ) 1,Phase n M) => (p 0,p 1)
  have m : Measurable v := by unfold v; fun_prop
  have u : v ∘ W=e := by
    funext z
    simp [v,W,T,e,equilibriumPath,microPath,preparedState_zero hν hg he]
  have b : v ∘ pathReverse ∘ W=r := by
    funext z
    simp [v,W,T,r,pathReverse,equilibriumPath,microPath,preparedState_zero hν hg he]
  have k := l.comp m
  rw [u,b] at k
  exact k

theorem reversed_sample_pair {f : Phase n M → ℝ} (m : Measurable f)
    {t : ℝ} (ht : 0≤t) :
    (∫ z : Ω, A t z*f (momentumReverse z.1) ∂μ₀)=microPair ν g ε S f t := by
  let v := fun p : Phase n M × Phase n M => sigma p.2.2*f (momentumReverse p.1)
  have mv : Measurable v :=
    (sigma_phase_continuous.measurable.comp measurable_snd).mul
      ((m.comp (momentumReverse_gibbs ν g ε).measurable).comp measurable_fst)
  have k := reverse_endpoints (M:=M) hν hg he hn ht
  have e := (k.comp mv).integral_eq
  have j (x : Phase n M) : momentumReverse (momentumReverse x)=x := by simp [momentumReverse]
  simp only [comp_def,v,reversed_source_even,j] at e
  exact e

theorem reversed_real_pair {f : Phase n M → ℝ} (m : Measurable f) (i : MemLp f 2 G)
    {t : ℝ} (ht : 0≤t) :
    (∫ x, R t x*f (momentumReverse x) ∂G)=microPair ν g ε S f t := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  have b := i.comp_measurePreserving (momentumReverse_gibbs ν g ε)
  have a : Integrable (fun z : Ω => A t z*f (momentumReverse z.1)) μ₀ :=
    (equilibrium_source_memLp hν hg he hn t).integrable_mul
      (b.comp_measurePreserving measurePreserving_fst)
  rw [←reversed_sample_pair hν hg he hn m ht]
  change _=∫ z : Ω, A t z*f (momentumReverse z.1) ∂Measure.prod G (bathLaw M)
  rw [integral_prod _ a]
  simp_rw [integral_mul_const]
  rfl


end
end SlabHeat3D
