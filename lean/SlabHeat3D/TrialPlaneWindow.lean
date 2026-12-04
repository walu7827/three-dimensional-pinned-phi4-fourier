import SlabHeat3D.FiniteSlabRecord

namespace SlabHeat3D
open MeasureTheory Set Function
open scoped NNReal
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

/-- A single bound for all observation times in the window and all cuts.
The same static trial pairing estimates both the cut response and the cut
heat second moment with the original (different) normalizations. -/
theorem physical_finite_slab_plane_window (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hε1 : ε≤1)
    (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p) {a b : ℝ} (ha : 1≤a)
    (s : ℝ≥0) (has : a≤(s:ℝ)) (hsb : (s:ℝ)≤b) (j : Fin n) :
    let T : ℝ≥0 := n*s
    let J := deriv (meanPlaneHeat n M ν g ε j T) 0/(area M*(T:ℝ))
    let F := (∫ z : PreparedSample n M,(planeHeat g j T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))
    let C := (transitStorageConstant ν g+Real.sqrt (∫ x,p x^2 ∂G))/Real.sqrt a+
      (2/3)*Real.sqrt b*Real.sqrt (∫ x,transitTrialResidual ν g ε p x^2 ∂G)
    |J-trialIntercept ν g ε p|≤C ∧ |F-trialIntercept ν g ε p|≤C := by
  let T : ℝ≥0 := n*s
  let V := (∫ z : PreparedSample n M,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))
  let F := (∫ z : PreparedSample n M,(planeHeat g j T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))
  let J := deriv (meanPlaneHeat n M ν g ε j T) 0/(area M*(T:ℝ))
  let I := trialIntercept ν g ε p
  let N := Real.sqrt (∫ x,p x^2 ∂G)
  let R := Real.sqrt (∫ x,transitTrialResidual ν g ε p x^2 ∂G)
  let K := transitStorageConstant ν g
  have ha' : 0<a := lt_of_lt_of_le zero_lt_one ha
  have hs : 0<(s:ℝ) := ha'.trans_le has
  have hv : |V-I|≤trialRecordBudget ν g ε p s := (physical_finite_slab_trial_bound hν hg hε hn hp (s:=s) hs).2
  have hplane : |J-V|+|F-V|≤K/Real.sqrt (s:ℝ) := physical_transit_plane_error hν hg hε hε1 j s (ha.trans has)
  have k0 : 0≤K := by dsimp only [K,transitStorageConstant]; positivity
  have ne : 0≤N := Real.sqrt_nonneg _
  have re : 0≤R := Real.sqrt_nonneg _
  have d : (K+N)/Real.sqrt (s:ℝ)≤(K+N)/Real.sqrt a :=
    div_le_div_of_nonneg_left (add_nonneg k0 ne) (Real.sqrt_pos.mpr ha') (Real.sqrt_le_sqrt has)
  have r : (2/3:ℝ)*Real.sqrt (s:ℝ)*R≤(2/3:ℝ)*Real.sqrt b*R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsb) (by norm_num)) re
  have e : K/Real.sqrt (s:ℝ)+trialRecordBudget ν g ε p s≤(K+N)/Real.sqrt a+(2/3)*Real.sqrt b*R := by
    rw [add_div] at d
    change K/_+(N/_+(2/3)*_*R)≤_
    linarith only [d,r]
  have aux (x : ℝ) (hx : |x-V|≤K/Real.sqrt (s:ℝ)) :
      |x-I|≤(K+N)/Real.sqrt a+(2/3)*Real.sqrt b*R :=
    (abs_sub_le x V I).trans ((add_le_add hx hv).trans e)
  exact ⟨aux J (by linarith only [hplane,abs_nonneg (F-V)]),
    aux F (by linarith only [hplane,abs_nonneg (J-V)])⟩

end
end SlabHeat3D
