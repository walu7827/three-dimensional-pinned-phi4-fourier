import SlabHeat3D.GradientModel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

private theorem close_entries {A B C D t : ℝ} {d e : Direction}
    (a : |A-(t+d.1)|≤1/100*‖d‖) (b : |B+d.2|≤1/100*‖d‖)
    (c : |C+d.2|≤1/100*‖d‖) (g : |D-(t-d.1)|≤1/100*‖d‖)
    (ht : 4*|t|≤‖e‖) (hd : ‖d-e‖≤‖e‖/32) :
    |A-e.1|+|B+e.2|≤3*‖e‖/8 ∧ |C+e.2|+|D+e.1|≤3*‖e‖/8 := by
  have n : ‖d‖≤2*‖e‖ := by
    have l := norm_add_le (d-e) e
    rw [sub_add_cancel] at l
    linarith only [l,hd,norm_nonneg e]
  have x := (norm_fst_le _).trans hd
  have y := (norm_snd_le _).trans hd
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,abs_le] at x y
  have k := abs_le.mp (le_refl |t|)
  rw [abs_le] at a b c g
  have r : |A-e.1|≤‖e‖/4+‖e‖/32+2*‖e‖/100 := by
    rw [abs_le]
    constructor <;> linarith only [a,x,k,ht,n]
  have l : |D+e.1|≤‖e‖/4+‖e‖/32+2*‖e‖/100 := by
    rw [abs_le]
    constructor <;> linarith only [g,x,k,ht,n]
  have m : |B+e.2|≤‖e‖/32+2*‖e‖/100 := by
    rw [abs_le]
    constructor <;> linarith only [b,y,n]
  have o : |C+e.2|≤‖e‖/32+2*‖e‖/100 := by
    rw [abs_le]
    constructor <;> linarith only [c,y,n]
  constructor <;> linarith only [r,l,m,o,norm_nonneg e]

variable {f : PlanePoint → ℝ} {s : ℝ} {b : Control} {c : Control → Direction}

theorem gradient_approx (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c) :
    ∀ᶠ p in 𝓝 ((b,0) : PlanePoint),
      DifferentiableAt ℝ (planeGrad f s p.1) p.2 ∧
      ∀ e : Direction, 4*|meanCurv f s (p.1,c p.1)|≤‖e‖ →
        ‖p.2-c p.1-e‖≤‖e‖/32 →
        ‖fderiv ℝ (planeGrad f s p.1) p.2-reflectPlane e‖≤3*‖e‖/8 := by
  filter_upwards [centered_matrix h hn hc (by norm_num : (0:ℝ)<1/100),
    h.smooth.eventually (by simp)] with p a g
  obtain ⟨diff,eq⟩ := gradient_derivative (b := p.1) (x := p.2) g s
  refine ⟨diff,?_⟩
  intro e ht hd
  obtain ⟨r,l⟩ := close_entries a.1 a.2.2.2 a.2.2.1 a.2.1 ht hd
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [ContinuousLinearMap.sub_apply,eq,reflect_apply,Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  let H := fderiv ℝ (fderiv ℝ f) p
  apply max_le
  · have k := (row_bound (s*H ax ax-e.1) (s*H ay ax+e.2) u).trans
      (mul_le_mul_of_nonneg_right r (norm_nonneg u))
    convert k using 2
    ring
  · have k := (row_bound (s*H ax ay+e.2) (s*H ay ay+e.1) u).trans
      (mul_le_mul_of_nonneg_right l (norm_nonneg u))
    convert k using 2
    ring

theorem gradient_separation (h : CubicAt f (b,0) s⁻¹) (hn : s≠0) (hc : Centered f s b c) :
    ∀ᶠ p in 𝓝 ((b,0) : PlanePoint),
      let r := ‖p.2-c p.1‖
      4*|meanCurv f s (p.1,c p.1)|≤r →
      ∀ y : Direction, ‖y-p.2‖≤r/32 →
        r*‖y-p.2‖≤8*‖planeGrad f s p.1 y-planeGrad f s p.1 p.2‖ := by
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp (gradient_approx h hn hc)
  have near : ContinuousAt (fun p : PlanePoint => dist p (b,0)+‖p.2-c p.1‖/32) (b,0) :=
    (continuousAt_id.dist continuousAt_const).add
      ((continuousAt_snd.sub (hc.smooth.continuousAt.comp continuousAt_fst)).norm.div_const 32)
  filter_upwards [near.eventually_lt continuousAt_const (by simpa [hc.origin] using hδ)]
    with p hp
  let e := p.2-c p.1
  intro r ht y hy
  let S := Metric.closedBall p.2 (r/32)
  have localGood (x : Direction) (hx : x ∈ S) :
      DifferentiableAt ℝ (planeGrad f s p.1) x ∧
      ‖fderiv ℝ (planeGrad f s p.1) x-reflectPlane e‖≤3*r/8 := by
    have k : dist x p.2≤r/32 := hx
    have l : dist (p.1,x) p≤r/32 := by
      rw [Prod.dist_eq]
      simpa using max_le (by positivity : (0:ℝ)≤r/32) k
    have j := good ((dist_triangle (p.1,x) p (b,0)).trans_lt
      (by exact lt_of_le_of_lt (add_le_add_left l _) ((add_comm _ _).trans_lt hp)))
    refine ⟨j.1,j.2 e ht ?_⟩
    change ‖x-c p.1-(p.2-c p.1)‖≤r/32
    rw [sub_sub_sub_cancel_right,←dist_eq_norm]
    exact k
  have err := (convex_closedBall p.2 (r/32)).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (localGood x hx).1) (fun x hx => (localGood x hx).2)
    (Metric.mem_closedBall_self (by positivity)) (show y ∈ S by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hy)
  let u := planeGrad f s p.1 y-planeGrad f s p.1 p.2
  let v := reflectPlane e (y-p.2)
  have t : ‖v‖≤‖u-v‖+‖u‖ := by simpa [add_comm] using norm_sub_le u (u-v)
  have lb : r*‖y-p.2‖≤2*‖v‖ := reflect_lower e _
  change ‖u-v‖≤3*r/8*‖y-p.2‖ at err
  change r*‖y-p.2‖≤8*‖u‖
  linarith only [lb,t,err]

end Dispersion

end
end SlabHeat3D
