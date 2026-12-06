import SlabHeat3D.PropagatedSource
import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-! Interaction of two initial displacements under the same microscopic bath.
Local constants here are pathwise, without exponential moment claims. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal Topology BigOperators ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem four_points {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0≤R) :
    ∃ K L : ℝ≥0, ∀ x y z w : E, ‖x‖≤R → ‖y‖≤R → ‖z‖≤R → ‖w‖≤R →
      ‖(f x-f y)-(f z-f w)‖ ≤ K*‖(x-y)-(z-w)‖+L*‖y-w‖*‖z-w‖ := by
  let S := closedBall (0:E) (3*R+1)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall (0:E) _) (isCompact_closedBall 0 (3*R+1))
  obtain ⟨L,hL⟩ := (hf.fderiv_right (m:=∞) (by simp)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0:E) _) (isCompact_closedBall 0 (3*R+1))
  refine ⟨K,L,?_⟩
  intro x y z w hx hy hz hw
  let v := z-w
  have hv : ‖v‖≤2*R := (norm_sub_le ..).trans (by linarith)
  have hseg (a : E) (ha : ‖a‖≤R) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : a+r • v ∈ S := by
    rw [mem_closedBall,dist_zero_right]
    have h := norm_add_le a (r • v)
    rw [norm_smul,Real.norm_of_nonneg hr.1] at h
    linarith [mul_le_of_le_one_left (norm_nonneg v) hr.2]
  let B := fun r : ℝ => f (y+r • v)-f (w+r • v)
  let J := fun r : ℝ => (fderiv ℝ f (y+r • v)-fderiv ℝ f (w+r • v)) v
  have hder (r : ℝ) : HasDerivAt B (J r) r := by
    have ha (a : E) := ((hasDerivAt_id' r).smul_const v).const_add a
    have hj (a : E) := ((hf.differentiable (by simp) (a+r • v)).hasFDerivAt.comp_hasDerivAt r (ha a))
    simpa only [B,J,one_smul,ContinuousLinearMap.sub_apply] using (hj y).sub (hj w)
  have hJ (r) (hr : r ∈ Ico (0:ℝ) 1) : ‖J r‖≤L*‖y-w‖*‖v‖ := by
    apply ((fderiv ℝ f (y+r • v)-fderiv ℝ f (w+r • v)).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := hL.dist_le_mul _ (hseg y hy ⟨hr.1,hr.2.le⟩) _ (hseg w hw ⟨hr.1,hr.2.le⟩)
    simpa only [dist_eq_norm,add_sub_add_right_eq_sub] using h
  have hB := norm_image_sub_le_of_norm_deriv_le_segment' (fun r (_ : r ∈ Icc (0:ℝ) 1) => (hder r).hasDerivWithinAt) hJ 1 ⟨zero_le_one,le_rfl⟩
  simp only [B,one_smul,zero_smul,add_zero,sub_zero,mul_one] at hB
  rw [show w+v=z by dsimp only [v]; abel] at hB
  have h1 := hK.dist_le_mul _ (show x ∈ S by rw [mem_closedBall,dist_zero_right]; linarith) _
    (show y+v ∈ S by simpa only [one_smul] using hseg y hy (r:=1) ⟨zero_le_one,le_rfl⟩)
  rw [dist_eq_norm,dist_eq_norm,show x-(y+v)=(x-y)-(z-w) by dsimp only [v]; abel] at h1
  have he : (f x-f y)-(f z-f w) = (f x-f (y+v)) + ((f (y+v)-f z)-(f y-f w)) := by abel
  rw [he]; exact (norm_add_le ..).trans (add_le_add h1 hB)


variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

/-- With a fixed future bath, deterministic initial points in a bounded ball
remain in a common bounded set and the time slices are uniformly Lipschitz
on that ball, including time zero. -/
private theorem bounded_initial_family (T : ℝ≥0) (noise : BathSample M) (d : ℝ) (hd : |d|≤2) (R : ℝ) :
    let X := fun (x : Phase n M) t => microPath ν g ε d (x,noise) t
    ∃ B L : ℝ, 0≤B ∧ 0≤L ∧ (∀ x, ‖x‖≤R → ∀ t ∈ Icc (0:ℝ) T, ‖X x t‖≤B) ∧
      ∀ x y, ‖x‖≤R → ‖y‖≤R → ∀ t ∈ Icc (0:ℝ) T, dist (X x t) (X y t)≤ L*dist x y := by
  obtain ⟨A,hA,V,_,hV,_,hU⟩ := physical_conditional_energy (n:=n) (M:=M) hν hg hε T (p:=1) zero_lt_one
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Phase n M) R).exists_bound_of_continuousOn
    ((smooth_energy ν g ε).continuous.sqrt.continuousOn)
  let U := A*|B|+V noise
  have h0 : 0≤U := add_nonneg (mul_nonneg hA (abs_nonneg _)) (hV noise)
  have hx (x : Phase n M) (hr : ‖x‖≤R) (t) (ht : t ∈ Icc (0:ℝ) T) :
      Real.sqrt (energy ν g ε (microPath ν g ε d (x,noise) t))≤U := by
    apply (hU x noise d hd t ht).trans; exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((hB x (by simpa only [mem_closedBall,dist_zero_right] using hr)).trans (le_abs_self B))) hA) _
  let K := 1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*U
  have hk : 0≤K := by dsimp [K]; positivity
  refine ⟨max (Real.sqrt (2*U^2)/ν) (Real.sqrt (2*U^2)),Real.exp (K*T),
    (Real.sqrt_nonneg _).trans (le_max_right ..),(Real.exp_pos _).le,?_,?_⟩
  · intro x hr t ht; exact phase_norm_of_energy_le hν hg hε (Real.sqrt_le_iff.mp (hx x hr t ht)).2
  · intro x y h1 h2 t ht
    rw [mul_comm]; exact (physical_initial_stability hν hg hε T d noise x y h0 (hx x h1) (hx y h2) ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)) dist_nonneg)

private theorem pair_derivative (T : ℝ≥0) (noise : BathSample M) (d : ℝ) (x y : Phase n M) {s : ℝ}
    (hs : s ∈ Ico 0 (T:ℝ)) :
    HasDerivWithinAt (fun r => microPath ν g ε d (x,noise) r-microPath ν g ε d (y,noise) r)
      (slabDrift ν g ε (microPath ν g ε d (x,noise) s)-slabDrift ν g ε (microPath ν g ε d (y,noise) s)) (Ici s) s := by
  have hx := (preparedState_record hν hg hε d T (x,noise)).deriv_sub_drive (smooth_slabDrift ν g ε).continuous hs
  have hy := (preparedState_record hν hg hε d T (y,noise)).deriv_sub_drive (smooth_slabDrift ν g ε).continuous hs
  apply (hx.sub hy).congr_of_mem _ (le_rfl : s≤s)
  intro r _
  change _ = (microPath ν g ε d (x,noise) r-(actualDrive d (x,noise) r-actualDrive d (x,noise) 0))-
    (microPath ν g ε d (y,noise) r-(actualDrive d (x,noise) r-actualDrive d (x,noise) 0))
  abel

/-- Two initial displacements propagated through the original slab, tested against a smooth observable. -/
theorem microscopic_test_four_points (f : Phase n M → ℝ) (hf : ContDiff ℝ ∞ f) (T : ℝ≥0) (noise : BathSample M) (d : ℝ) (hd : |d|≤2) (R : ℝ) :
    let F := fun (x : Phase n M) t => f (microPath ν g ε d (x,noise) t)
    ∃ C : ℝ, 0≤C ∧ ∀ x y z w, ‖x‖≤R → ‖y‖≤R → ‖z‖≤R → ‖w‖≤R → ∀ t ∈ Icc (0:ℝ) T,
      |(F x t-F y t)-(F z t-F w t)| ≤ C*(‖(x-y)-(z-w)‖+‖y-w‖*‖z-w‖) := by
  let X := fun (x : Phase n M) t => microPath ν g ε d (x,noise) t
  let b := slabDrift (n:=n) (M:=M) ν g ε
  obtain ⟨B,G,hB,hG,hX,hL⟩ := bounded_initial_family hν hg hε T noise d hd R
  obtain ⟨K,L,hb⟩ := four_points (smooth_slabDrift (n:=n) (M:=M) ν g ε) hB
  obtain ⟨P,Q,hf4⟩ := four_points hf hB
  let A := (K:ℝ)+1
  have hA : 0<A := by dsimp [A]; positivity
  let D := (L:ℝ)*G^2
  let E := Real.exp (A*T)
  let C := (P:ℝ)*E*(1+D/A)+(Q:ℝ)*G^2
  have hD : 0≤D := by dsimp [D]; positivity
  have hE : 0≤E := (Real.exp_pos _).le
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x y z w h1 h2 h3 h4 t ht
  let e := ‖(x-y)-(z-w)‖
  let a := ‖y-w‖*‖z-w‖
  let U := fun r => (X x r-X y r)-(X z r-X w r)
  let V := fun r => (b (X x r)-b (X y r))-(b (X z r)-b (X w r))
  have he : 0≤e := norm_nonneg _
  have ha : 0≤a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc (j : Phase n M) : Continuous (X j) := (preparedState_continuous hν hg hε d (j,noise)).comp continuous_real_toNNReal
  have h0 : ‖U 0‖ ≤ e := by simp [U,X,microPath,preparedState_zero hν hg hε,e]
  have hpair (r) (hr : r ∈ Icc 0 (T:ℝ)) :
      ‖X y r-X w r‖*‖X z r-X w r‖ ≤ G^2*a := by
    have m := mul_le_mul (hL y w h2 h4 r hr) (hL z w h3 h4 r hr) dist_nonneg (mul_nonneg hG dist_nonneg)
    simp only [dist_eq_norm] at m
    dsimp only [a]; exact m.trans_eq (by ring)
  have hv (r) (hr : r ∈ Ico 0 (T:ℝ)) : ‖V r‖ ≤ A*‖U r‖+D*a := by
    have hi : r ∈ Icc 0 (T:ℝ) := ⟨hr.1,hr.2.le⟩
    have hh := hb _ _ _ _ (hX x h1 r hi) (hX y h2 r hi) (hX z h3 r hi) (hX w h4 r hi)
    apply hh.trans
    change (K:ℝ)*‖U r‖+_*_*_ ≤ _
    dsimp only [D,A]; nlinarith only [mul_le_mul_of_nonneg_left (hpair r hi) L.coe_nonneg,norm_nonneg (U r)]
  have hu := norm_le_gronwallBound_of_norm_deriv_right_le (((hc x).sub (hc y)).sub ((hc z).sub (hc w))).continuousOn
    (fun r hr => (pair_derivative hν hg hε T noise d x y hr).sub (pair_derivative hν hg hε T noise d z w hr)) h0 hv t ht
  have hEt : Real.exp (A*t)≤E := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA.le)
  rw [gronwallBound_of_K_ne_0 hA.ne',sub_zero] at hu
  have hu' : ‖U t‖ ≤ E*e + (D/A)*E*a := by
    apply hu.trans
    have hm := mul_le_mul_of_nonneg_left (hEt.trans' (sub_le_self (Real.exp (A*t)) zero_le_one)) (div_nonneg (mul_nonneg hD ha) hA.le)
    exact (add_le_add (mul_le_mul_of_nonneg_left hEt he) hm).trans_eq (by ring)
  have hh := hf4 _ _ _ _ (hX x h1 t ht) (hX y h2 t ht) (hX z h3 t ht) (hX w h4 t ht)
  apply hh.trans; change (P:ℝ)*‖U t‖+_*_*_ ≤ C*(e+a)
  dsimp only [C]; nlinarith only [mul_le_mul_of_nonneg_left hu' P.coe_nonneg,
    mul_le_mul_of_nonneg_left (hpair t ht) Q.coe_nonneg,
    mul_nonneg (mul_nonneg (mul_nonneg P.coe_nonneg hE) (div_nonneg hD hA.le)) he,
    mul_nonneg (mul_nonneg P.coe_nonneg hE) ha,mul_nonneg (mul_nonneg Q.coe_nonneg (sq_nonneg G)) he]

/-- For the true evolved source on any one realized reservoir path and fixed
initial ball, the effect of two initial displacements differs by their
mismatch and by a quadratic cross term. No averaging of this local constant
is used or asserted. -/
theorem microscopic_source_four_points (T : ℝ≥0) (noise : BathSample M) (d : ℝ) (hd : |d|≤2) (R : ℝ) :
    let F := fun (x : Phase n M) t => sigma (microPath ν g ε d (x,noise) t).2
    ∃ C : ℝ, 0≤C ∧ ∀ x y z w, ‖x‖≤R → ‖y‖≤R → ‖z‖≤R → ‖w‖≤R → ∀ t ∈ Icc (0:ℝ) T,
      |(F x t-F y t)-(F z t-F w t)| ≤ C*(‖(x-y)-(z-w)‖+‖y-w‖*‖z-w‖) := by
  exact microscopic_test_four_points hν hg hε (fun x => sigma x.2) (by unfold sigma; fun_prop) T noise d hd R

end
end SlabHeat3D
