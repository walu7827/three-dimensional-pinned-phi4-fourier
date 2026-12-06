import SlabHeat3D.EndpointAdjoint
import SlabHeat3D.ThermalRestart

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "W" => bathLaw M
local notation "info" => equilibriumEndpointSigma n M ν g ε

/-- A past L² weight represented on the true state at a fixed restart.
The representative is independent of the terminal test. -/
theorem equilibrium_restart_weight (hn : 0<n) (s : ℝ≥0) {A : PreparedSample n M → ℝ} (hA : MemLp A 2 P) :
    let X := preparedState (n:=n) (M:=M) ν g ε 0 s
    ∃ H : Phase n M → ℝ, Measurable H ∧ MemLp H 2 G ∧
      ∀ f : Phase n M → ℝ, Measurable f → MemLp f 2 G →
        (∫ z,A z*f (X z) ∂P)=∫ x,H x*f x ∂G := by
  intro X
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  have hx := equilibrium_state_measurePreserving (M:=M) hν hg hε hn s
  have law := preparedState_equilibrium_law (M:=M) hn hν hg hε s
  have hm : (info s) ≤ (inferInstance : MeasurableSpace (PreparedSample n M)) := hx.measurable.comap_le
  have C : StronglyMeasurable[info s] (P[A | info s]) := stronglyMeasurable_condExp
  obtain ⟨H,hH,eq⟩ := C.exists_eq_measurable_comp (f:=X)
  have h2 : MemLp H 2 G := by
    rw [←hx.map_eq,memLp_map_measure_iff hH.aestronglyMeasurable hx.aemeasurable]
    change MemLp (H ∘ X) 2 P; rw [←eq]; exact hA.condExp
  refine ⟨H,hH.measurable,h2,?_⟩
  intro f hf hf2
  let B := f ∘ X
  have hb : MemLp B 2 P := hf2.comp_measurePreserving hx
  have mb : StronglyMeasurable[info s] B := (hf.comp (Measurable.of_comap_le (le_rfl : (info s) ≤ (info s)))).stronglyMeasurable
  have he := condExp_mul_of_stronglyMeasurable_right mb (hA.integrable_mul hb) (hA.integrable (by norm_num))
  symm
  calc
    _ = ∫ z,H (X z)*B z ∂P := (law.integral_comp (hH.measurable.mul hf).aestronglyMeasurable).symm
    _ = ∫ z,((P[A | info s])*B) z ∂P := by rw [eq]; rfl
    _ = _ := (integral_congr_ae he.symm).trans (integral_condExp hm)

/-- The same conditional weight tests every square-integrable function of
the current state *and* independent future bath. In particular it can test
a family of short-window difference quotients with one fixed representative. -/
theorem physical_weighted_restart (hn : 0<n) (s : ℝ≥0) {A : PreparedSample n M → ℝ}
    (hmA : Measurable[bathFiltration n M s] A) (hA : MemLp A 2 P) :
    let X := preparedState (n:=n) (M:=M) ν g ε 0 s
    ∃ H : Phase n M → ℝ, Measurable H ∧ MemLp H 2 G ∧
      ∀ F : PreparedSample n M → ℝ, Measurable F → MemLp F 2 P →
        (∫ z,A z*F (X z,futureBath s z) ∂P)=∫ z,H z.1*F z ∂P := by
  intro X
  obtain ⟨H,hH,hH2,pair⟩ := equilibrium_restart_weight hν hg hε hn s hA
  refine ⟨H,hH,hH2,?_⟩
  intro F hm hf
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  letI : IsProbabilityMeasure G := gibbs_probability hν hg hε
  have hx := equilibrium_state_measurePreserving (M:=M) hν hg hε hn s
  let AX := fun z : PreparedSample n M => (A z,X z)
  have hax : Measurable[bathFiltration n M s] AX := hmA.prodMk ((preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted s)
  have hmAX := hax.mono ((bathFiltration n M).le s) le_rfl
  let D := (P).map AX
  letI : IsProbabilityMeasure D := Measure.isProbabilityMeasure_map hmAX.aemeasurable
  have law := physical_restart_product hν hg hε s hax
  have mX : MeasurePreserving AX P D := ⟨hmAX,rfl⟩
  have fresh := mX.prod (MeasurePreserving.id W)
  let k := fun p : (ℝ × Phase n M) × BathSample M => p.1.1*F (p.1.2,p.2)
  have mk : Measurable k := (measurable_fst.comp measurable_fst).mul
    (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have i1 : Integrable (fun p : PreparedSample n M × BathSample M => A p.1*F (X p.1,p.2)) ((P).prod W) :=
    (hA.comp_measurePreserving measurePreserving_fst).integrable_mul (hf.comp_measurePreserving (hx.prod (MeasurePreserving.id W)))
  have i2 : Integrable (fun p : PreparedSample n M => H p.1*F p) P :=
    (hH2.comp_measurePreserving measurePreserving_fst).integrable_mul hf
  calc
    _ = ∫ p,k p ∂D.prod W := law.integral_comp mk.aestronglyMeasurable
    _ = ∫ p : PreparedSample n M × BathSample M,A p.1*F (X p.1,p.2) ∂(P).prod W :=
      (fresh.hasLaw.integral_comp mk.aestronglyMeasurable).symm
    _ = ∫ w,∫ z,A z*F (X z,w) ∂P ∂W := integral_prod_symm _ i1
    _ = ∫ w,∫ x,H x*F (x,w) ∂G ∂W := by
      apply integral_congr_ae
      filter_upwards [hf.integrable_sq.prod_left_ae] with w hw
      have hs := hm.comp (measurable_id.prodMk (measurable_const (a:=w)))
      exact pair _ hs ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr hw)
    _ = _ := (integral_prod_symm _ i2).symm

end
end SlabHeat3D
