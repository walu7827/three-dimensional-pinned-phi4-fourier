import SlabHeat3D.CornerCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter
/-- Parameters are full squared pinning, normal speed and the two free angles. -/
abbrev Params := ℝ × ℝ × ℝ × ℝ
def base (m : ℝ) (v z : RealTriple) : Params := (m,v.1,z.2.1,z.2.2)
def offset (p : Params) := p.1+6-2*Real.cos p.2.2.1-2*Real.cos p.2.2.2
def disc (p : Params) := (p.2.1^2)^2+1-p.2.1^2*offset p
def rootCos (p : Params) := p.2.1^2-Real.sqrt (disc p)
def argument (a : ℝ) (p : Params) := Real.sin a*rootCos p
def normalAngle (a : ℝ) (p : Params) := a-Real.arcsin (argument a p)
def graph (a : ℝ) (p : Params) : RealTriple := (normalAngle a p,p.2.2.1,p.2.2.2)
def Regular (a : ℝ) (p : Params) : Prop :=
  0<p.1 ∧ 0<Real.sin a*p.2.1 ∧ 0<disc p ∧ -1<argument a p ∧ argument a p<1

theorem regular_open (a : ℝ) {p : Params} (h : Regular a p) :
    ∀ᶠ q in 𝓝 p, Regular a q := by
  have m : ContinuousAt (fun q : Params => q.1) p := by fun_prop
  have s : ContinuousAt (fun q : Params => Real.sin a*q.2.1) p := by fun_prop
  have d : ContinuousAt disc p := by unfold disc offset; fun_prop
  have c : ContinuousAt (argument a) p := by unfold argument rootCos disc offset; fun_prop
  exact (continuousAt_const.eventually_lt m h.1).and
    ((continuousAt_const.eventually_lt s h.2.1).and
    ((continuousAt_const.eventually_lt d h.2.2.1).and
    ((continuousAt_const.eventually_lt c h.2.2.2.1).and
    (c.eventually_lt continuousAt_const h.2.2.2.2))))

theorem normal_smooth {a : ℝ} {p : Params} (h : Regular a p) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (normalAngle a) p := by
  have d : ContDiffAt ℝ n disc p := by unfold disc offset; fun_prop
  have c : ContDiffAt ℝ n (argument a) p := by
    exact contDiffAt_const.mul ((by fun_prop : ContDiffAt ℝ n (fun q : Params => q.2.1^2) p).sub
      (d.sqrt h.2.2.1.ne'))
  exact contDiffAt_const.sub ((Real.contDiffAt_arcsin h.2.2.2.1.ne' h.2.2.2.2.ne).comp p c)

theorem normal_at_center {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hc : Corner z) :
    Regular z.1 (base m v z) ∧ graph z.1 (base m v z)=z := by
  have hp := wave_pos hm z
  have s : 0<Real.sin z.1*v.1 := by
    rw [(stationary_iff _ _ _).mp hs]
    change 0<Real.sin z.1*(Real.sin z.1/wave m z)
    rw [← mul_div_assoc,←pow_two,sin_unit hc.1]
    positivity
  have vn : v.1≠0 := right_ne_zero_of_mul s.ne'
  have o : offset (base m v z)=latticeEnergy m z := by
    simp [offset,base,latticeEnergy,hc.1]
  have c := (stationary_circle hm hs).1
  rw [hc.1] at c
  have d : disc (base m v z)=(v.1^2)^2 := by
    rw [disc,o]
    simp only [base]
    linarith only [c]
  have e : argument z.1 (base m v z)=0 := by
    rw [argument,rootCos,d,Real.sqrt_sq (sq_nonneg _)]
    simp [base]
  refine ⟨⟨hm,s,d.symm ▸ (by positivity),by rw [e]; norm_num,by rw [e]; norm_num⟩,?_⟩
  rw [graph,normalAngle,e,Real.arcsin_zero,sub_zero]
  rfl

theorem normal_cos {a : ℝ} (ha : Real.cos a=0) {p : Params} (h : Regular a p) :
    Real.cos (normalAngle a p)=rootCos p := by
  rw [normalAngle,Real.cos_sub,ha,Real.sin_arcsin h.2.2.2.1.le h.2.2.2.2.le,
    zero_mul,zero_add,argument,←mul_assoc,←pow_two,sin_unit ha,one_mul]

theorem normal_equation {a : ℝ} (ha : Real.cos a=0) {p : Params} (h : Regular a p) :
    Real.sin (normalAngle a p)=p.2.1*wave p.1 (graph a p) := by
  have sa := sin_unit ha
  have c := normal_cos ha h
  have o : latticeEnergy p.1 (graph a p)=offset p-2*rootCos p := by
    simp only [latticeEnergy,graph,c,offset]
    ring
  have e : 1-argument a p ^ 2=(Real.sin a*p.2.1*wave p.1 (graph a p))^2 := by
    rw [argument,mul_pow,sa,mul_pow,wave_sq h.1,o,mul_pow,sa,rootCos]
    have d := Real.sq_sqrt h.2.2.1.le
    unfold disc at d ⊢
    linear_combination -d
  have hp := mul_pos h.2.1 (wave_pos h.1 (graph a p))
  rw [normalAngle,Real.sin_sub,ha,zero_mul,sub_zero,Real.cos_arcsin,e,
    Real.sqrt_sq hp.le,←mul_assoc,←mul_assoc,←pow_two,sa,one_mul]

theorem normal_critical {a : ℝ} (ha : Real.cos a=0) {p : Params} (h : Regular a p)
    (v : RealTriple) (hv : v.1=p.2.1) :
    first p.1 v (graph a p) (1,0,0)=0 := by
  have e : Real.sin (graph a p).1=p.2.1*wave p.1 (graph a p) := normal_equation ha h
  simp [first,slope,dot3,sine,e,hv,(wave_pos h.1 (graph a p)).ne']

theorem normal_curvature {a : ℝ} (ha : Real.cos a=0) {p : Params} (h : Regular a p) :
    second p.1 (graph a p) (1,0,0) (1,0,0) =
      -Real.sqrt (disc p)/wave p.1 (graph a p) ∧
    second p.1 (graph a p) (1,0,0) (1,0,0) < 0 := by
  have hp := wave_pos h.1 (graph a p)
  have e : slope p.1 (graph a p) (1,0,0)=p.2.1 := by
    have f : Real.sin (graph a p).1=p.2.1*wave p.1 (graph a p) := normal_equation ha h
    simp [slope,dot3,sine,f,hp.ne']
  have c : bend (graph a p) (1,0,0) (1,0,0)=rootCos p := by
    simpa [bend,graph] using normal_cos ha h
  rw [second,e,c,rootCos,←pow_two]
  have d := Real.sqrt_pos.2 h.2.2.1
  constructor
  · ring
  · exact div_neg_of_neg_of_pos (by linarith only [d]) hp

end Dispersion

end
end SlabHeat3D
