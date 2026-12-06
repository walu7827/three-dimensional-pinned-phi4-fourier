import SlabHeat3D.ScalarLatticeKernel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

def dot3 (v u : RealTriple) := v.1*u.1+v.2.1*u.2.1+v.2.2*u.2.2
def sine (z : RealTriple) := (Real.sin z.1,Real.sin z.2.1,Real.sin z.2.2)
def wave (m : ℝ) (z : RealTriple) := Real.sqrt (latticeEnergy m z)
def phase (m : ℝ) (v z : RealTriple) := wave m z-dot3 v z
def speed (k : FrequencyTriple) (t : ℝ) : RealTriple := (k.1/t,k.2.1/t,k.2.2/t)
def bend (z u d : RealTriple) :=
  Real.cos z.1*u.1*d.1+Real.cos z.2.1*u.2.1*d.2.1+Real.cos z.2.2*u.2.2*d.2.2
def slope (m : ℝ) (z u : RealTriple) := dot3 (sine z) u / wave m z
def first (m : ℝ) (v z u : RealTriple) := slope m z u-dot3 v u
def second (m : ℝ) (z u d : RealTriple) :=
  (bend z u d-slope m z u*slope m z d)/wave m z

def Along (z : ℝ → RealTriple) (u : RealTriple) (r : ℝ) : Prop :=
  HasDerivAt (fun s => (z s).1) u.1 r ∧ HasDerivAt (fun s => (z s).2.1) u.2.1 r ∧
    HasDerivAt (fun s => (z s).2.2) u.2.2 r

theorem kernel_phase (m : ℝ) (k : FrequencyTriple) {t : ℝ} (ht : t ≠ 0) :
    scalarKernel m (-1) t k =
      tripleAverage (fun z => Complex.exp (((-t*phase m (speed k t) z : ℝ):ℂ)*I)) := by
  unfold scalarKernel
  congr 1
  funext z
  unfold character3 harmonic latticePhase phase speed dot3 wave
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp
  ring

variable {m r : ℝ} {z u : ℝ → RealTriple} {d a : RealTriple}
theorem wave_pos (hm : 0<m) (x : RealTriple) : 0<wave m x :=
  Real.sqrt_pos.2 (lattice_energy_pos hm x)

theorem wave_sq (hm : 0<m) (x : RealTriple) : wave m x ^ 2=latticeEnergy m x :=
  Real.sq_sqrt (lattice_energy_pos hm x).le

theorem dot_along (hz : Along z d r) (v : RealTriple) :
    HasDerivAt (fun s => dot3 v (z s)) (dot3 v d) r :=
  ((hz.1.const_mul _).add (hz.2.1.const_mul _)).add (hz.2.2.const_mul _)

theorem wave_along (hm : 0<m) (hz : Along z d r) :
    HasDerivAt (fun s => wave m (z s)) (slope m (z r) d) r := by
  have he : HasDerivAt (fun s => latticeEnergy m (z s)) (2*dot3 (sine (z r)) d) r := by
    apply (((hasDerivAt_const r (m+6)).sub (hz.1.cos.const_mul 2) |>.sub
      (hz.2.1.cos.const_mul 2) |>.sub (hz.2.2.cos.const_mul 2))).congr_deriv
    simp only [dot3,sine]
    ring
  apply (he.sqrt (lattice_energy_pos hm _).ne').congr_deriv
  unfold slope wave
  ring

theorem phase_along (hm : 0<m) (hz : Along z d r) (v : RealTriple) :
    HasDerivAt (fun s => phase m v (z s)) (first m v (z r) d) r :=
  (wave_along hm hz).sub (dot_along hz v)

theorem sine_along (hz : Along z d r) (hu : Along u a r) :
    HasDerivAt (fun s => dot3 (sine (z s)) (u s))
      (bend (z r) d (u r)+dot3 (sine (z r)) a) r := by
  apply (((hz.1.sin.mul hu.1).add (hz.2.1.sin.mul hu.2.1)).add
    (hz.2.2.sin.mul hu.2.2)).congr_deriv
  simp only [dot3,sine,bend]
  ring

theorem slope_along (hm : 0<m) (hz : Along z d r) (hu : Along u a r) :
    HasDerivAt (fun s => slope m (z s) (u s))
      (second m (z r) d (u r)+slope m (z r) a) r := by
  have hn := (wave_pos hm (z r)).ne'
  apply ((sine_along hz hu).div (wave_along hm hz) hn).congr_deriv
  unfold second slope
  field_simp
  ring

theorem mixed_along (hm : 0<m) (hz : Along z d r) (v e : RealTriple) :
    HasDerivAt (fun s => first m v (z s) e) (second m (z r) d e) r := by
  have hc : Along (fun _ => e) (0,0,0) r :=
    ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  have h := (slope_along hm hz hc).sub_const (dot3 v e)
  simpa only [first,slope,dot3,mul_zero,add_zero,zero_div] using h

end Dispersion

end
end SlabHeat3D
