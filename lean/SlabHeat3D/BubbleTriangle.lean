import SlabHeat3D.EvenTriangle
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

def bubbleTriangle (f : ℝ → ℝ) (L : ℝ) :=
  upperIntegral L (fun x y => (y-x)*f |x| * f |y|)

theorem bubble_triangle_bound {L : ℝ} (hl : 0≤L) {f : ℝ → ℝ}
    (c : Continuous f) (p : ∀ t, 0≤f t) :
    bubbleTriangle f L≤4*bubbleMoment f 0 L*bubbleMoment f 1 L := by
  let a := fun x : ℝ => f |x|
  let b := fun x : ℝ => |x| * f |x|
  let F := fun x y => (y-x)*f |x| * f |y|
  let G := fun x y => b x*a y+a x*b y
  have ca : Continuous a := c.comp continuous_abs
  have cb : Continuous b := continuous_abs.mul ca
  have cf : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have cg : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
  have le : upperIntegral L F≤upperIntegral L G := by
    apply intervalIntegral.integral_mono_on (by linarith : -L≤L)
      ((upper_continuous L cf).intervalIntegrable _ _) ((upper_continuous L cg).intervalIntegrable _ _)
    intro x hx
    have u : Continuous (F x) := cf.comp (continuous_const.prodMk continuous_id)
    have v : Continuous (G x) := cg.comp (continuous_const.prodMk continuous_id)
    apply intervalIntegral.integral_mono_on hx.2 (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)
    intro y _
    have h : y-x≤|x|+|y| := by linarith only [le_abs_self y,neg_le_abs x]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (p _)) (p _)).trans_eq
      (by unfold G a b; ring)
  have e := reflect_triangle L cg (by intro x y; simp [G,a,b])
  have row (x) : (∫ y in -L..L, G x y)=
      b x*(∫ y in -L..L, a y)+a x*(∫ y in -L..L, b y) := by
    unfold G
    rw [intervalIntegral.integral_add ((show Continuous (fun y => b x*a y) from continuous_const.mul ca).intervalIntegrable _ _)
      ((show Continuous (fun y => a x*b y) from continuous_const.mul cb).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have i : (∫ x in -L..L, a x)=2*bubbleMoment f 0 L := by
    simpa only [bubbleMoment,pow_zero,one_mul] using abs_interval hl c
  have j : (∫ x in -L..L, b x)=2*bubbleMoment f 1 L := by
    simpa only [bubbleMoment,pow_one] using abs_interval hl
      (show Continuous (fun x => x*f x) from continuous_id.mul c)
  simp only [row,i,j] at e
  rw [intervalIntegral.integral_add ((show Continuous (fun x => b x*(2*bubbleMoment f 0 L)) from cb.mul continuous_const).intervalIntegrable _ _)
    ((show Continuous (fun x => a x*(2*bubbleMoment f 1 L)) from ca.mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,i,j] at e
  exact le.trans (by linarith only [e])

/-- The positive triangle majorant in Round 3 (21), uniformly for
all subwindows. No estimate of the external contraction is assumed. -/
theorem slab_triangle_decay {ν B A D : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], 1≤n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4), ε^2*n≤D →
    ∀ L : ℝ, 0≤L → L≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      (162*ε^4*((n:ℝ)+1)/(4*ν^4))*bubbleTriangle (slabBubble U) L≤C*(n:ℝ)^(-((1:ℝ)/6)) := by
  obtain ⟨E,C,p,k,q,h⟩ := slab_bubble_scale (D := D) hν hb ha
  refine ⟨E,C,p,k,q,?_⟩
  intro n M inst hn aspect ε hε he hs bound L l r U
  apply (mul_le_mul_of_nonneg_left
    (bubble_triangle_bound l (bubble_continuous U) (fun _ => Real.sqrt_nonneg _))
    (by positivity : 0≤162*ε^4*((n:ℝ)+1)/(4*ν^4))).trans
  apply le_trans _ (h n M hn aspect ε hε he hs bound L l r)
  exact le_of_eq (by ring)

end
end SlabHeat3D
