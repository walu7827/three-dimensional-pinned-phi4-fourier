import SlabHeat3D.NormalBranch
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def freePath (m : ℝ) (v z d : RealTriple) (s : ℝ) : Params :=
  (m,v.1,z.2.1+s*d.2.1,z.2.2+s*d.2.2)

def reducedRay (m : ℝ) (v z : RealTriple) (x y s : ℝ) :=
  phase m v (graph z.1 (freePath m v z (tangent z x y) s))

/-- Differentiating the solved normal equation pins down the normal
component of the tangent, with no assumption about the graph derivative. -/
theorem lift_tangent {m : ℝ} (hm : 0<m) {v z d : RealTriple} (hc : Corner z)
    (hk : dot3 (sine z) d=0) {g : ℝ → RealTriple} (hg : g 0=z)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), first m v (g s) (1,0,0)=0)
    {b : ℝ} (hb : Along g (b,d.2.1,d.2.2) 0) : b=d.1 := by
  have eq : (fun s => first m v (g s) (1,0,0)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := he
  have e := (mixed_along hm hb v (1,0,0)).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq eq)
  rw [hg] at e
  have hn := (wave_pos hm z).ne'
  have sn : Real.sin z.1 ≠ 0 := by
    intro h
    have := sin_unit hc.1
    simp [h] at this
  simp [second,bend,hc.1,slope,dot3,sine,hn,sn] at e
  simp only [dot3,sine] at hk
  apply mul_left_cancel₀ sn
  linarith only [e,hk]

/-- A direct evaluation on the actual smooth normal branch. No splitting
lemma, choice of critical curve or Taylor coefficient is an input. -/
theorem reduced_ray_jet {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) (x y : ℝ) :
    let f := reducedRay m v z x y
    deriv f 0=0 ∧ deriv (deriv f) 0=0 ∧
      HasDerivAt (deriv (deriv f)) (6*harmonicCubic x y/Real.sqrt (m+6)) 0 := by
  have hc := (small_rank_iff hm z).mp hr
  obtain ⟨reg,center⟩ := normal_at_center hm hs hc
  let d := tangent z x y
  let p := freePath m v z d
  let f := fun s => normalAngle z.1 (p s)
  let g := fun s => graph z.1 (p s)
  let u := fun s => (deriv f s,d.2.1,d.2.2)
  let a := fun s => (deriv (deriv f) s,(0:ℝ),(0:ℝ))
  have e : p 0=base m v z := by simp [p,freePath,base]
  have hg : g 0=z := by rw [show g 0=graph z.1 (p 0) from rfl,e,center]
  have hp : ContDiffAt ℝ 3 p 0 := by unfold p freePath; fun_prop
  have hf : ContDiffAt ℝ 3 f 0 :=
    (normal_smooth (show Regular z.1 (p 0) by rwa [e]) 3).comp 0 hp
  have hf' : ContDiffAt ℝ 2 (deriv f) 0 := hf.derivWithin (by norm_num)
  have hf'' : ContDiffAt ℝ 1 (deriv (deriv f)) 0 := hf'.derivWithin (by norm_num)
  have lin (b c s : ℝ) : HasDerivAt (fun t => b+t*c) c s := by
    simpa using ((hasDerivAt_id' s).mul_const c).const_add b
  have dg : ∀ᶠ s in 𝓝 (0:ℝ), Along g (u s) s := by
    filter_upwards [hf.eventually (by norm_num)] with s hs'
    exact ⟨(hs'.differentiableAt (by norm_num)).hasDerivAt,lin _ _ _,lin _ _ _⟩
  have du : ∀ᶠ s in 𝓝 (0:ℝ), Along u (a s) s := by
    filter_upwards [hf'.eventually (by norm_num)] with s hs'
    exact ⟨(hs'.differentiableAt (by norm_num)).hasDerivAt,
      hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have da : Along a (deriv (deriv (deriv f)) 0,0,0) 0 :=
    ⟨(hf''.differentiableAt (by norm_num)).hasDerivAt,
      hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have he : ∀ᶠ s in 𝓝 (0:ℝ), first m v (g s) (1,0,0)=0 := by
    have t : Tendsto p (𝓝 0) (𝓝 (base m v z)) := e ▸ hp.continuousAt
    filter_upwards [t.eventually (regular_open _ reg)] with s hs'
    exact normal_critical hc.1 hs' v rfl
  have eq : deriv f 0=d.1 := lift_tangent hm hc (tangent_kernel hc x y) hg he dg.self_of_nhds
  have ht : u 0=tangent (g 0) x y := by
    rw [hg]
    exact Prod.ext eq rfl
  exact corner_normal_jet hm dg du da (hg.symm ▸ hs) (hg.symm ▸ hr) ht

end Dispersion

end
end SlabHeat3D
