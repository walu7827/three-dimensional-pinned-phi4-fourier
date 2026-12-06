import SlabHeat3D.BareScoreBound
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

/-- Move the harmonic group from W to D₄. The unchanged quadratic is
precisely the vanishing L₀Q term in the skew-adjoint calculation. -/
theorem bare_harmonic_transfer (hν : 0<ν) (h : PacketPoint → ℂ) (X t : ℝ)
    {D W : Ph → ℂ} (d : TG D) (w : TG W) :
    (∫ x,D (bareState ν (-t) x)*(bareQuadratic ν h X x*W x) ∂bareLaw ν)=
      ∫ x,D x*(bareQuadratic ν h X x*W (bareState ν t x)) ∂bareLaw ν := by
  have c : TG (fun x => D (bareState ν (-t) x)*(bareQuadratic ν h X x*W x)) :=
    (bare_flow_growth ν (-t) d).mul ((bare_quadratic_growth ν h X).mul w)
  rw [←(bare_flow_law hν t).hasLaw.integral_comp c.1.continuous.aestronglyMeasurable]
  simp only [Function.comp_apply,bare_state_add,neg_add_cancel,bare_state_zero,bare_test_invariant hν]

theorem bare_inverse_time_deriv (hν : 0<ν) {F : Ph → ℂ} (h : TG F) (t : ℝ) :
    HasDerivAt (fun s => ∫ x,bareQuartic ν (bareState ν (-s) x)*F x ∂bareLaw ν)
      (-(∫ x,bareScore ν (bareState ν (-t) x)*F x ∂bareLaw ν)) t := by
  let g := fun s (x : Ph) => bareQuartic ν (bareState ν (-s) x)*F x
  let v := fun s (x : Ph) => -(bareScore ν (bareState ν (-s) x)*F x)
  have a (s) : TG (g s) := (bare_flow_growth ν _ (bare_quartic_growth ν)).mul h
  have b (s) : TG (v s) := ((bare_flow_growth ν _ (bare_score_growth ν)).mul h).neg
  have d (x : Ph) (s : ℝ) : HasDerivAt (fun r => g r x) (v s x) s := by
    have e := ((bare_quartic_deriv ν (-s) x).scomp s (hasDerivAt_id' s).neg).mul_const (F x)
    simpa only [g,v,Function.comp_apply,neg_smul,one_smul,neg_mul] using e
  obtain ⟨B,i,u⟩ := bare_score_bound hν h
  have q : ∀ᵐ x ∂bareLaw ν,∀ s ∈ (univ : Set ℝ),‖v s x‖≤B x := by
    filter_upwards with x s _
    simpa only [v,norm_neg] using u x (-s)
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=g) (F':=v) (x₀:=t)
    (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 t)
    (Eventually.of_forall fun s => (a s).1.continuous.aestronglyMeasurable)
    (bare_integrable ν (a t)) (b t).1.continuous.aestronglyMeasurable q i
    (ae_of_all _ fun x s _ => d x s)
  rw [←integral_neg]
  exact r.2

def bareEndpoint (ν : ℝ) (h f : PacketPoint → ℂ) (X t : ℝ) (x : Ph) :=
  bareQuartic ν x*(bareQuadratic ν h X x*bareForce ν f X (bareState ν t x))

theorem bare_endpoint_deriv (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    HasDerivAt (fun s => ∫ x : Ph,bareEndpoint ν h f X s x ∂bareLaw ν)
      (-(∫ x : Ph,bareScore ν x*(bareQuadratic ν h X x*
        bareForce ν f X (bareState ν t x)) ∂bareLaw ν)) t := by
  have w := bare_force_growth (n:=n) (M:=M) ν f X
  have d := bare_inverse_time_deriv hν ((bare_quadratic_growth ν h X).mul w) t
  simp only [Pi.mul_apply] at d
  simp_rw [bare_harmonic_transfer hν h X _ (bare_quartic_growth ν) w,
    bare_harmonic_transfer hν h X _ (bare_score_growth ν) w] at d
  exact d

end
end SlabHeat3D
