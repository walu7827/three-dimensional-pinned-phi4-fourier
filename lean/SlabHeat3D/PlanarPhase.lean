import SlabHeat3D.SpatialJets
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter
abbrev Control := ℝ × RealTriple
abbrev PlanePoint := Control × Direction
def axis (d : Direction) : PlanePoint := (0,d)
def ex : Direction := (1,0)
def ey : Direction := (0,1)

def planeArgs (z : RealTriple) (p : PlanePoint) :=
  freePath p.1.1 p.1.2 z (tangent z p.2.1 p.2.2) 1

def planar (z : RealTriple) (p : PlanePoint) :=
  phase p.1.1 p.1.2 (graph z.1 (planeArgs z p))

theorem plane_at_zero (z : RealTriple) (b : Control) :
    planeArgs z (b,0)=base b.1 b.2 z := by
  simp [planeArgs,freePath,tangent,flipAt,base]

theorem plane_ray (z : RealTriple) (b : Control) (d : Direction) :
    (fun t : ℝ => planar z ((b,0)+t • axis d))=reducedRay b.1 b.2 z d.1 d.2 := by
  funext t
  have e : planeArgs z ((b,0)+t • axis d)=freePath b.1 b.2 z (tangent z d.1 d.2) t := by
    simp [planeArgs,axis,freePath,tangent,flipAt]
    constructor <;> ring
  rw [planar,e]
  simp [axis,reducedRay]

theorem planar_smooth {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) : ContDiffAt ℝ ⊤ (planar z) ((m,v),0) := by
  have h : Regular z.1 (planeArgs z ((m,v),0)) := by
    rw [plane_at_zero]
    exact (normal_at_center hm hs ((small_rank_iff hm z).mp hr)).1
  have g : ContDiffAt ℝ ⊤ (planeArgs z) ((m,v),0) := by
    unfold planeArgs freePath tangent flipAt
    fun_prop
  have a := (normal_smooth h ⊤).comp (f := planeArgs z) ((m,v),0) g
  let G := fun p => graph z.1 (planeArgs z p)
  have gs : ContDiffAt ℝ ⊤ G ((m,v),0) := a.prodMk g.snd.snd
  have e : ContDiffAt ℝ ⊤ (fun p : PlanePoint => p.1.1+6-2*Real.cos (G p).1-
      2*Real.cos (G p).2.1-2*Real.cos (G p).2.2) ((m,v),0) := by fun_prop
  have l : ContDiffAt ℝ ⊤ (fun p : PlanePoint => dot3 p.1.2 (G p)) ((m,v),0) := by
    unfold dot3
    fun_prop
  exact (e.sqrt (lattice_energy_pos hm (G ((m,v),0))).ne').sub l

theorem planar_diagonal {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) (d : Direction) :
    fderiv ℝ (fderiv ℝ (planar z)) ((m,v),0) (axis d) (axis d)=0 ∧
    tensor3 (planar z) ((m,v),0) (axis d) (axis d) (axis d)=
      6*harmonicCubic d.1 d.2/Real.sqrt (m+6) := by
  have e := ray_jets (planar_smooth hm hs hr) (axis d)
  dsimp only at e
  rw [plane_ray] at e
  have g := reduced_ray_jet hm hs hr d.1 d.2
  exact ⟨e.1.symm.trans g.2.1,e.2.symm.trans g.2.2.deriv⟩

/-- The two free angular displacements are an invertible linear change
of planar coordinates. Its determinant has constant absolute value. -/
theorem free_angle_det {z : RealTriple} (h : Corner z) :
    let u := tangent z 1 0
    let w := tangent z 0 1
    |u.2.1*w.2.2-u.2.2*w.2.1|=2*Real.sqrt 3 := by
  have a (x : ℝ) (hx : Real.cos x=0) : |Real.sin x|=1 := by
    rw [←Real.sqrt_sq_eq_abs,sin_unit hx,Real.sqrt_one]
  simp [tangent,flipAt,abs_mul,a _ h.2.1,a _ h.2.2,abs_of_nonneg (Real.sqrt_nonneg 3)]

end Dispersion

end
end SlabHeat3D
