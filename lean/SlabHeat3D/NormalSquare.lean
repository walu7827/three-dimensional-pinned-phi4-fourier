import SlabHeat3D.SmoothRemainder
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

abbrev ChartPoint := Params × ℝ

def shifted (a : ℝ) (q : ChartPoint) : RealTriple :=
  (normalAngle a q.1+q.2,q.1.2.2.1,q.1.2.2.2)

def divisor (a : ℝ) (q : ChartPoint) :=
  wave q.1.1 (shifted a q)+wave q.1.1 (graph a q.1)+q.1.2.1*q.2

def numerator (a : ℝ) (q : ChartPoint) :=
  q.1.2.1^2+2*Real.cos (normalAngle a q.1)*rem2 Real.cos q.2-
    2*Real.sin (normalAngle a q.1)*rem2 Real.sin q.2

def weight (a : ℝ) (q : ChartPoint) := numerator a q/divisor a q

theorem normal_factor {a : ℝ} (ha : Real.cos a=0) {q : ChartPoint} (h : Regular a q.1)
    (v : RealTriple) (hv : v.1=q.1.2.1) :
    (phase q.1.1 v (graph a q.1)-phase q.1.1 v (shifted a q))*divisor a q =
      q.2^2*numerator a q := by
  have e := wave_sq h.1 (graph a q.1)
  have f := wave_sq h.1 (shifted a q)
  have c := rem2_exact Real.cos q.2
  have s := rem2_exact Real.sin q.2
  simp only [Real.deriv_cos,Real.deriv_sin,Real.sin_zero,Real.cos_zero] at c s
  have k := normal_equation ha h
  simp only [latticeEnergy,graph,shifted,Real.cos_add] at e f
  simp only [phase,divisor,numerator,dot3,hv]
  simp only [graph,shifted] at k ⊢
  linear_combination e-f-2*Real.cos (normalAngle a q.1)*c+
    2*Real.sin (normalAngle a q.1)*s-2*q.2*k

theorem divisor_center {a : ℝ} {p : Params} (h : Regular a p) :
    divisor a (p,0)=2*wave p.1 (graph a p) ∧ 0<divisor a (p,0) := by
  have e : divisor a (p,0)=2*wave p.1 (graph a p) := by
    simp [divisor,shifted,graph,two_mul]
  exact ⟨e,e.symm ▸ mul_pos (by norm_num) (wave_pos h.1 _)⟩

theorem weight_center {a : ℝ} (ha : Real.cos a=0) {p : Params} (h : Regular a p) :
    weight a (p,0)=Real.sqrt (disc p)/(2*wave p.1 (graph a p)) ∧ 0<weight a (p,0) := by
  have e : numerator a (p,0)=Real.sqrt (disc p) := by
    simp only [numerator,normal_cos ha h,rootCos]
    linear_combination (p.2.1^2-Real.sqrt (disc p))*trig_remainders.1-
      Real.sin (normalAngle a p)*trig_remainders.2
  rw [weight,e,(divisor_center h).1]
  exact ⟨rfl,div_pos (Real.sqrt_pos.2 h.2.2.1) (mul_pos (by norm_num) (wave_pos h.1 _))⟩

theorem divisor_smooth {a : ℝ} {p : Params} (h : Regular a p) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (divisor a) (p,0) := by
  have t : ContDiffAt ℝ n (fun q : ChartPoint => normalAngle a q.1) (p,0) :=
    ContDiffAt.comp (f := Prod.fst) (g := normalAngle a) (p,0) (normal_smooth h n) contDiffAt_fst
  have f : ContDiffAt ℝ n (fun q : ChartPoint => latticeEnergy q.1.1 (shifted a q)) (p,0) := by
    simp only [latticeEnergy,shifted]
    fun_prop
  have g : ContDiffAt ℝ n (fun q : ChartPoint => latticeEnergy q.1.1 (graph a q.1)) (p,0) := by
    simp only [latticeEnergy,graph]
    fun_prop
  exact ((f.sqrt (lattice_energy_pos h.1 _).ne').add
    (g.sqrt (lattice_energy_pos h.1 _).ne')).add (by fun_prop)

theorem weight_smooth {a : ℝ} {p : Params} (h : Regular a p) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (weight a) (p,0) := by
  have t : ContDiffAt ℝ n (fun q : ChartPoint => normalAngle a q.1) (p,0) :=
    ContDiffAt.comp (f := Prod.fst) (g := normalAngle a) (p,0) (normal_smooth h n) contDiffAt_fst
  have c : ContDiffAt ℝ n (fun q : ChartPoint => rem2 Real.cos q.2) (p,0) :=
    (smooth_rem2 Real.analyticAt_cos n).comp (f := Prod.snd) (p,0) contDiffAt_snd
  have s : ContDiffAt ℝ n (fun q : ChartPoint => rem2 Real.sin q.2) (p,0) :=
    (smooth_rem2 Real.analyticAt_sin n).comp (f := Prod.snd) (p,0) contDiffAt_snd
  apply ContDiffAt.div _ (divisor_smooth h n) (divisor_center h).2.ne'
  unfold numerator
  fun_prop

def normalMap (a : ℝ) (q : ChartPoint) : ChartPoint :=
  (q.1,q.2*Real.sqrt (weight a q))

theorem split_near {a : ℝ} (ha : Real.cos a=0) {p : Params} (h : Regular a p) :
    ∀ᶠ q in 𝓝 ((p,0) : ChartPoint), ∀ v : RealTriple, v.1=q.1.2.1 →
      phase q.1.1 v (shifted a q)=phase q.1.1 v (graph a q.1)-(normalMap a q).2^2 := by
  have d := (divisor_smooth h 1).continuousAt.eventually_ne (divisor_center h).2.ne'
  have w := continuousAt_const.eventually_lt (weight_smooth h 1).continuousAt (weight_center ha h).2
  have r : Tendsto Prod.fst (𝓝 ((p,0) : ChartPoint)) (𝓝 p) := continuous_fst.continuousAt
  filter_upwards [d,w,r.eventually (regular_open a h)] with q hd hw hq v hv
  simp only [normalMap,mul_pow,Real.sq_sqrt hw.le]
  unfold weight
  have e := normal_factor ha hq v hv
  field_simp
  linear_combination -e

end Dispersion

end
end SlabHeat3D
