import SlabHeat3D.Haar205Finite
import SlabHeat3D.Haar205Norm
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
variable {ν : ℝ}

private theorem short_error205 (p : 0<ν) {T d : ℝ} (ht : 0≤T)
    (k : SlabGrid n M) (j : Bool)
    (a : ∀ t ∈ Icc 0 T,‖gridCube205 ν t k-h205 ν t (gridPoint 0 k).2‖≤d) :
    ‖(∫ t in Icc (0:ℝ) T,finiteReturn205 ν t k j)-
      (∫ t in Icc (0:ℝ) T,returnWave205 ν t (gridPoint 0 k).2 j)‖≤d*2*T := by
  have c : Continuous (fun t => returnWave205 ν t (gridPoint 0 k).2 j) :=
    (return_cont205 p j).curry_left
  rw [←integral_sub (finite_cont205 p k j).integrableOn_Icc c.integrableOn_Icc]
  refine (norm_setIntegral_le_of_norm_le_const (C:=d*2) isCompact_Icc.measure_lt_top ?_).trans_eq ?_
  · intro t h
    change ‖gridCube205 ν t k*barePolarFlow ν t (gridPoint 0 k) true j-
      h205 ν t (gridPoint 0 k).2*barePolarFlow ν t (gridPoint 0 k) true j‖≤_
    rw [←sub_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_right (a t h) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (bare_rotation_unit _ _ _ _ _) ((norm_nonneg _).trans (a t h)))
  · rw [Real.volume_real_Icc,sub_zero,max_eq_left ht]

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem entry_limit205 (p : 0<ν) (hm : Tendsto m atTop atTop) {r : ℝ} (hr : 0<r) :
    ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,∀ (k : SlabGrid n (m n)) (i j : Bool),
      ‖finiteSymbol205 ν T k i j-infiniteSymbol205 ν (gridPoint 0 k).2 i j‖≤r := by
  have c : Continuous (fun k : SlabWave => (6:ℂ)*(bareFrequency ν (0,k):ℂ)⁻¹) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (omega_cont205 ν)).inv₀
      (fun k => Complex.ofReal_ne_zero.mpr (bare_frequency_pos p (0,k)).ne'))
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  filter_upwards [eventually_ge_atTop 0,return_tail205 p (by positivity : 0<r/12)] with T ht tail
  let d := r/(24*(T+1)+|C|)
  have dp : 0<d := by unfold d; positivity
  have e : d*(24*(T+1)+|C|)=r := div_mul_cancel₀ _ (by positivity)
  filter_upwards [sample205 p hm T dp] with n a k i j
  simp only [finiteSymbol205,infiniteSymbol205,of_apply]
  split
  · rw [←mul_sub,norm_mul,norm_neg,Complex.norm_ofNat]
    have u := short_error205 p ht k j (fun t h => a t h k)
    have v := tail (gridPoint 0 k).2 j
    rw [norm_sub_rev] at v
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add u v)) (by norm_num : (0:ℝ)≤6)).trans ?_
    nlinarith only [e,dp,mul_nonneg dp.le (abs_nonneg C)]
  · split
    · change ‖(6:ℂ)*(bareFrequency ν (0,(gridPoint 0 k).2):ℂ)⁻¹*gridCube205 ν 0 k-
        6*(bareFrequency ν (0,(gridPoint 0 k).2):ℂ)⁻¹*h205 ν 0 (gridPoint 0 k).2‖≤r
      rw [←mul_sub,norm_mul]
      refine (mul_le_mul ((b _ trivial).trans (le_abs_self C)) (a 0 ⟨le_rfl,ht⟩ k)
        (norm_nonneg _) (abs_nonneg C)).trans ?_
      nlinarith only [e,dp,mul_nonneg dp.le ht]
    · simpa using hr.le

/-- Only the infinite symbol is integrated to infinity. The finite
periodic board is always cut at fixed T before taking the size limit. -/
theorem periodic_limit205 (p : 0<ν) (hm : Tendsto m atTop atTop) {r : ℝ} (hr : 0<r) :
    ∀ᶠ T : ℝ in atTop,∀ᶠ n in atTop,
      ‖periodicCut205 ν T-(infiniteBoard205 ν : Matrix (SlabCoord (Site n (m n)))
        (SlabCoord (Site n (m n))) ℝ)‖≤r := by
  filter_upwards [entry_limit205 p hm (by positivity : 0<r/2)] with T a
  filter_upwards [a] with n b
  refine (multiplier_norm205 (by positivity : 0≤r/2) _
    (fun k => finiteSymbol205 ν T k-infiniteSymbol205 ν (gridPoint 0 k).2) ?_ b).trans_eq (by ring)
  intro v k i
  have e (A B : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ) :
      complexStiffness (A-B)=complexStiffness A-complexStiffness B := by
    ext; simp [complexStiffness]
  rw [e,sub_mulVec]
  simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib,←finite_action205 p,←infinite_action205 p]
  simp only [gridPair,gridTransform,Pi.sub_apply,mul_sub,sum_sub_distrib]

end
end SlabHeat3D.EulerSum
