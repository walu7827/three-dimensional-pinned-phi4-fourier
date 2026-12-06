import SlabHeat3D.SitePositionMoments
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace SlabHeat3D
open MeasureTheory Set
open scoped BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε

/-- A uniform exponential square-moment bound for each actual displacement.
The constant is independent of the number of layers, transverse area, and
nonnegative quartic and spring couplings. -/
theorem gibbs_site_exp_square (i : Site n M) :
    let F := fun x : Phase n M => Real.exp (ν^2*x.1 i^2/4)
    Integrable F G ∧ ∫ x,F x ∂G ≤ 2 := by
  let F := fun x : Phase n M => Real.exp (ν^2*x.1 i^2/4)
  let A := fun (k : ℕ) (x : Phase n M) => (ν^2*x.1 i^2/4)^k/(k.factorial:ℝ)
  have ha (k) (x) : 0≤A k x := by dsimp [A]; positivity
  have hfm : Measurable F := by unfold F; fun_prop
  have hi : Integrable F G := by
    apply (gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg hε (θ:=1/2) (by norm_num)).mono' hfm.aestronglyMeasurable
    apply ae_of_all; intro x; change ‖Real.exp _‖≤Real.exp _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; apply Real.exp_le_exp.mpr
    have hs := (energy_coercive ν hg hε x)
    have hc := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Site n M => ν^2*x.1 j^2/2) (fun j _ => by positivity) (Finset.mem_univ i)
    linarith only [hs,hc,show 0≤∑ j : Site n M,x.2 j^2/2 by positivity]
  have eqA (k) (x : Phase n M) : A k x=((ν^2)^k*x.1 i^(2*k))/(4^k*(k.factorial:ℝ)) := by
    dsimp [A]; rw [div_pow,mul_pow,pow_mul]; ring
  have intA k : Integrable (A k) G := by
    simp_rw [show A k=fun x => ((ν^2)^k*x.1 i^(2*k))/(4^k*(k.factorial:ℝ)) from funext (eqA k)]
    exact (((gibbs_position_power_ibp hν hg hε i (2*k)).1).const_mul _).div_const _
  have hprod (k : ℕ) : (∏ j ∈ Finset.range k,((2*j:ℕ)+1:ℝ))≤2^k*(k.factorial:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ,Nat.factorial_succ,pow_succ]; push_cast at ih ⊢
      apply (mul_le_mul ih (show (2:ℝ)*k+1≤2*((k:ℝ)+1) by linarith) (by positivity) (by positivity)).trans_eq
      ring
  have bound (k) : (∫ x,A k x ∂G)≤(1/2:ℝ)^k := by
    simp_rw [eqA]; rw [integral_div,integral_const_mul,div_le_iff₀ (by positivity : 0<(4:ℝ)^k*k.factorial)]
    apply ((gibbs_site_even_moment hν hg hε k i).trans (hprod k)).trans_eq
    rw [←mul_assoc,←mul_pow]; norm_num
  have eqnorm (k) : (∫ x,‖A k x‖ ∂G)=(∫ x,A k x ∂G) := by simp_rw [Real.norm_of_nonneg (ha k _)]
  have hsum : Summable (fun k => ∫ x,A k x ∂G) := Summable.of_nonneg_of_le (fun k => integral_nonneg (ha k)) bound summable_geometric_two
  have hsum' : Summable (fun k => ∫ x,‖A k x‖ ∂G) := by simpa only [eqnorm] using hsum
  have eqF (x) : (∑' k,A k x)=F x := by rw [show F x=Real.exp (ν^2*x.1 i^2/4) from rfl,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have heq := integral_tsum_of_summable_integral_norm intA hsum'
  simp_rw [eqF] at heq
  exact ⟨hi,heq ▸ (hsum.tsum_le_tsum bound summable_geometric_two).trans_eq tsum_geometric_two⟩

/-- A dimension-uniform two-sided tail bound for any site on the original
interacting slab, including the endpoints. -/
theorem gibbs_site_displacement_tail (i : Site n M) {R : ℝ} (hR : 0≤R) :
    (G).real {x : Phase n M | R≤|x.1 i|} ≤ 2*Real.exp (-(ν^2*R^2/4)) := by
  obtain ⟨hi,hb⟩ := gibbs_site_exp_square hν hg hε i
  let F := fun x : Phase n M => Real.exp (ν^2*x.1 i^2/4)
  let c := ν^2*R^2/4
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun x : Phase n M => (Real.exp_pos (ν^2*x.1 i^2/4)).le)) hi (Real.exp c)
  have heq : {x : Phase n M | R≤|x.1 i|}={x : Phase n M | Real.exp c≤F x} := by
    ext x; change R≤|x.1 i| ↔ Real.exp c≤Real.exp (ν^2*x.1 i^2/4)
    rw [Real.exp_le_exp]; dsimp only [c]; constructor
    · intro e; have he := pow_le_pow_left₀ hR e 2; rw [sq_abs] at he; nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg ν)]
    · intro e
      have he : R^2≤|x.1 i|^2 := by rw [sq_abs]; exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hν)).mp (by linarith only [e])
      exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (abs_nonneg _) he
  rw [heq]; change _≤2*Real.exp (-c)
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos c),mul_comm]
  exact h.trans hb

end
end SlabHeat3D
