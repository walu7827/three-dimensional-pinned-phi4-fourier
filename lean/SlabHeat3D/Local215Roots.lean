import SlabHeat3D.Local215Series
import SlabHeat3D.Read192Stack
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped MatrixOrder
open private root_eq192 inv_eq192 spectral_error192 from SlabHeat3D.Read192Roots

/-- Truncate just before the first power that can reach the chosen entry.
All constants are fixed before the dimensions and the coupling. -/
private theorem decay215 {ν : ℝ} (p : 0<ν) (b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (ν^2) (forwardCost ν 1 ^ 2)))
    (e : ∀ x : ℝ,0<x → f x=x^b) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (i j : Site n M),|(cfc f (physicalHartree n M p zero_le_one a s)) i j|≤
        L*Real.exp (-t*slabDistance i j) := by
  obtain ⟨q,hq,L,lp,approx⟩ := series215 (sq_pos_of_pos p) (sq_nonneg (forwardCost ν 1)) b
  refine ⟨-Real.log q,neg_pos.mpr (Real.log_neg hq.1 hq.2),L,lp,?_⟩
  intro n M _ ε a s i j
  let A := physicalHartree n M p zero_le_one a s
  obtain ⟨P,deg,err⟩ := approx (slabSteps i j)
  have z : (Polynomial.aeval A P) i j=0 := by
    rcases deg with rfl|d
    · simp
    · exact polynomial_range192 p a s P i j d
  have sub := spectrum192 (n:=n) (M:=M) p a s
  have H := (physical_Hartree_posDef (n:=n) (M:=M) p zero_le_one a s).isHermitian.isSelfAdjoint
  have dp := mul_pos lp (pow_pos hq.1 (slabSteps i j))
  have w : ‖cfc f A-Polynomial.aeval A P‖≤L*q^(slabSteps i j) := by
    rw [←cfc_polynomial P _ H,←cfc_sub _ _ _ (hf.mono sub) P.continuous.continuousOn]
    refine spectral_error192 p a s _ ((hf.mono sub).sub P.continuous.continuousOn) dp fun x hx => ?_
    rw [e x ((sq_pos_of_pos p).trans_le (sub hx).1)]
    exact err x (sub hx)
  have r := entry192 dp.le (array192 w) i j
  rw [Matrix.sub_apply,z,sub_zero] at r
  rw [neg_neg,slabDistance,mul_comm (Real.log q),Real.exp_nat_mul,Real.exp_log hq.1]
  exact r

theorem roots_decay215 {ν : ℝ} (p : 0<ν) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (i j : Site n M),
      let U := hartreeEnergyRoot n M p zero_le_one a s
      |U i j|≤L*Real.exp (-t*slabDistance i j) ∧
        |U⁻¹ i j|≤L*Real.exp (-t*slabDistance i j) := by
  obtain ⟨t,tp,L,lp,h⟩ := decay215 p (1/2) Real.sqrt Real.continuous_sqrt.continuousOn
    (fun x _ => Real.sqrt_eq_rpow x)
  obtain ⟨u,up,D,dp,g⟩ := decay215 p (-(1/2)) (fun x => (Real.sqrt x)⁻¹)
    (Real.continuous_sqrt.continuousOn.inv₀ fun _ hx =>
      (Real.sqrt_pos_of_pos ((sq_pos_of_pos p).trans_le hx.1)).ne')
    (fun x hx => by dsimp only; rw [Real.rpow_neg hx.le,Real.sqrt_eq_rpow])
  refine ⟨min t u,lt_min tp up,max L D,lt_max_of_lt_left lp,?_⟩
  intro n M _ ε a s i j
  dsimp only
  have d := slab_distance_nonneg i j
  rw [inv_eq192,root_eq192]
  constructor
  · refine (h n M a s i j).trans (mul_le_mul (le_max_left _ _) ?_ (Real.exp_pos _).le
      (lp.le.trans (le_max_left _ _)))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) d)
  · refine (g n M a s i j).trans (mul_le_mul (le_max_right _ _) ?_ (Real.exp_pos _).le
      (dp.le.trans (le_max_right _ _)))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) d)

end
end SlabHeat3D.EulerSum
