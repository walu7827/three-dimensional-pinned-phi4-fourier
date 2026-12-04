import SlabHeat3D.RidgeIntegral
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Filter

def cosineWeight (a h : ℝ) :=
  -2*Real.cos a*rem2 Real.cos h + 2*Real.sin a*rem2 Real.sin h

theorem cosine_weight_zero (a : ℝ) : cosineWeight a 0=Real.cos a := by
  unfold cosineWeight
  linear_combination -Real.cos a*trig_remainders.1+Real.sin a*trig_remainders.2

theorem cosine_increment (a h : ℝ) :
    -2*Real.cos (a+h)+2*Real.cos a-2*Real.sin a*h=cosineWeight a h*h*h := by
  have c := rem2_exact Real.cos h
  have s := rem2_exact Real.sin h
  simp only [Real.deriv_cos,Real.deriv_sin,Real.sin_zero,Real.cos_zero] at c s
  rw [Real.cos_add,cosineWeight]
  linear_combination 2*Real.cos a*c-2*Real.sin a*s

theorem cosine_weight_smooth {p : AngularPoint} {a h : AngularPoint → ℝ}
    (sa : ContDiffAt ℝ ⊤ a p) (sh : ContDiffAt ℝ ⊤ h p) (zero : h p=0) :
    ContDiffAt ℝ ⊤ (fun x => cosineWeight (a x) (h x)) p := by
  have c := smooth_rem2 Real.analyticAt_cos ⊤
  have s := smooth_rem2 Real.analyticAt_sin ⊤
  rw [←zero] at c s
  exact ((contDiffAt_const.mul sa.cos).mul (c.comp p sh)).add
    ((contDiffAt_const.mul sa.sin).mul (s.comp p sh))

def planeDen (m : ℝ) (v z h : RealTriple) := wave m (z+h)+wave m z+dot3 v h

def planeNum (v z h e d : RealTriple) :=
  cosineWeight z.1 h.1*e.1*d.1+cosineWeight z.2.1 h.2.1*e.2.1*d.2.1+
    cosineWeight z.2.2 h.2.2*e.2.2*d.2.2-dot3 v e*dot3 v d

theorem plane_difference {m : ℝ} (hm : 0<m) {v z h : RealTriple}
    (crit : first m v z h=0) :
    (phase m v (z+h)-phase m v z)*planeDen m v z h=planeNum v z h h h := by
  have a := wave_sq hm (z+h)
  have b := wave_sq hm z
  have c := (div_eq_iff (wave_pos hm z).ne').mp (sub_eq_zero.mp crit :
    dot3 (sine z) h/wave m z=dot3 v h)
  simp only [phase,planeDen,planeNum,latticeEnergy,dot3,sine,Prod.fst_add,Prod.snd_add] at a b c ⊢
  linear_combination a-b+2*c+cosine_increment z.1 h.1+
    cosine_increment z.2.1 h.2.1+cosine_increment z.2.2 h.2.2

theorem plane_expansion (v z h e d : RealTriple) (x y : ℝ) :
    planeNum v z h (x • e+y • d) (x • e+y • d)=
      planeNum v z h e e*x^2+2*planeNum v z h e d*x*y+planeNum v z h d d*y^2 := by
  simp only [planeNum,dot3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem plane_center {m : ℝ} {v z : RealTriple} (hv : Stationary m v z) (e d : RealTriple) :
    planeNum v z 0 e d/planeDen m v z 0=second m z e d/2 := by
  have a : slope m z e=dot3 v e := sub_eq_zero.mp (hv e)
  have b : slope m z d=dot3 v d := sub_eq_zero.mp (hv d)
  simp only [second,bend,a,b,planeDen,planeNum,add_zero,Prod.fst_zero,Prod.snd_zero,
    cosine_weight_zero,dot3,mul_zero]
  rw [←two_mul]
  ring
end Dispersion

end
end SlabHeat3D
