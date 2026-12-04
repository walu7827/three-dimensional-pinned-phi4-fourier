import SlabHeat3D.CornerSplitting
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

private theorem partial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {p : E × ℝ} (h : ContDiffAt ℝ ⊤ F p) :
    ContDiffAt ℝ ⊤ (fun q : E × ℝ => deriv (fun s => F (q.1,s)) q.2) p := by
  let f := fun (q : E × ℝ) (s : ℝ) => F (q.1,s)
  have e : ContDiffAt ℝ ⊤ (Function.uncurry f) (p,p.2) :=
    h.comp (p,p.2) (f := fun w : (E × ℝ) × ℝ => (w.1.1,w.2)) (by fun_prop)
  have d := ContDiffAt.fderiv (f := f) (g := Prod.snd) e
    (contDiffAt_snd (n := ⊤)) le_top
  exact d.clm_apply (contDiffAt_const (c := (1:ℝ)))

/-- The reference corner stays fixed. The mass, all three velocities,
and the two free angles vary independently. -/
abbrev Moving := ℝ × RealTriple × ℝ × ℝ
abbrev Direction := ℝ × ℝ

def movingBase (z : RealTriple) (q : Moving) (d : Direction) (s : ℝ) :=
  freePath q.1 q.2.1 (z.1,q.2.2) (tangent z d.1 d.2) s

def movingRay (z : RealTriple) (q : Moving) (d : Direction) (s : ℝ) :=
  phase q.1 q.2.1 (graph z.1 (movingBase z q d s))

def third (z : RealTriple) (q : Moving) (d : Direction) :=
  deriv (deriv (deriv (movingRay z q d))) 0

theorem moving_smooth {z : RealTriple} {q : Moving} (d : Direction)
    (h : Regular z.1 (movingBase z q d 0)) :
    ContDiffAt ℝ ⊤ (fun w : (Moving × Direction) × ℝ => movingRay z w.1.1 w.1.2 w.2)
      ((q,d),0) := by
  let P := fun w : (Moving × Direction) × ℝ => movingBase z w.1.1 w.1.2 w.2
  have g : ContDiffAt ℝ ⊤ P ((q,d),0) := by
    simp only [P,movingBase,freePath,tangent,flipAt]
    fun_prop
  have angle := (normal_smooth h ⊤).comp (f := P) ((q,d),0) g
  have smooth : ContDiffAt ℝ ⊤ (fun w => graph z.1 (P w)) ((q,d),0) :=
    angle.prodMk g.snd.snd
  let G := fun w => graph z.1 (P w)
  have gs : ContDiffAt ℝ ⊤ G ((q,d),0) := smooth
  have e : ContDiffAt ℝ ⊤ (fun w => w.1.1.1+6-2*Real.cos (G w).1-
      2*Real.cos (G w).2.1-2*Real.cos (G w).2.2) ((q,d),0) := by fun_prop
  have b : ContDiffAt ℝ ⊤ (fun w => dot3 w.1.1.2.1 (G w)) ((q,d),0) := by
    unfold dot3
    fun_prop
  exact (e.sqrt (lattice_energy_pos h.1 (G ((q,d),0))).ne').sub b

theorem third_continuous {z : RealTriple} {q : Moving} (d : Direction)
    (h : Regular z.1 (movingBase z q d 0)) :
    ContinuousAt (fun w : Moving × Direction => third z w.1 w.2) (q,d) := by
  have e := partial_smooth (partial_smooth (partial_smooth (moving_smooth d h)))
  exact e.continuousAt.comp (f := fun w => (w,(0:ℝ))) (continuousAt_id.prodMk
    continuousAt_const)

theorem uniform_corner_cubic {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ q in 𝓝 ((m,v,z.2) : Moving), ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1,
      |third z q (x,y)-6*harmonicCubic x y/Real.sqrt (m+6)|<δ := by
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let c : Moving := (m,v,z.2)
  have reg := (normal_at_center hm hs ((small_rank_iff hm z).mp hr)).1
  let err := fun w : Moving × Direction =>
    |third z w.1 w.2-6*harmonicCubic w.2.1 w.2.2/Real.sqrt (m+6)|
  have all : ∀ᶠ q in 𝓝 c, ∀ d ∈ K, err (q,d)<δ := by
    apply compact.eventually_forall_of_forall_eventually
    intro d _
    have r : Regular z.1 (movingBase z c d 0) := by
      simpa [movingBase,c,freePath,base] using reg
    have t : ContinuousAt err (c,d) :=
      ((third_continuous d r).sub (by unfold harmonicCubic; fun_prop)).abs
    apply t.eventually_lt continuousAt_const
    have eq : third z c d=6*harmonicCubic d.1 d.2/Real.sqrt (m+6) :=
      (reduced_ray_jet hm hs hr d.1 d.2).2.2.deriv
    simpa only [err,eq,sub_self,abs_zero] using hd
  exact all.mono fun _ h x hx y hy => h (x,y) ⟨hx,hy⟩

end Dispersion

end
end SlabHeat3D
