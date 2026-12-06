import SlabHeat3D.Weak213Parts
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

variable {k : ℕ}
local notation "G" => gibbs n M ν 1 ε
local notation "Y" => complexObservable p zero_le_one a U
local notation "X" => ComplexSlots J (k+2)
local notation "H" => Lp ℂ 2 G
local notation "L" => equilibriumAction ν 1 ε
local notation "T" => harmonicAction U
local notation "Z" => gradeMap213 (k:=k) (M:=M) p a s
local notation "W" => generatorMap213 (k:=k) (M:=M) p a s
local notation "A" => driftMap213 (k:=k) (M:=M) p a s
local notation "budget" => (ε*Real.exp (fullGradeExponent ν 1*(((k+4:ℕ):ℝ)+1)^4)≤1/10)
variable (hn : 0<n)
local notation "μ" => volume.restrict (Ioc (0:ℝ) B)

/-- Both terms come from (212). The first includes the two traces.
The second pays (176) and the ascent on the input and its velocity. -/
def rate213 (ν B : ℝ) (k : ℕ) (R e : ℝ) (n : ℕ) :=
  let b := (√(2*((k+2).factorial:ℝ)))^2*R
  let c := driftCost213 ν k e^2*R
  √(3*(B*b+2*((2*b+2*B^2*b)/B))/((n:ℝ)+1))+√(2*c+2*B^2*c)

theorem rate_zero213 {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (ν B : ℝ) (k : ℕ) (R : ℝ) :
    Tendsto (fun n => rate213 ν B k R (e n) n) atTop (𝓝 0) := by
  let b := (√(2*((k+2).factorial:ℝ)))^2*R
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have u := ((tendsto_const_nhds (x:=3*(B*b+2*((2*b+2*B^2*b)/B)))).div_atTop t).sqrt
  have c : Continuous (fun z => driftCost213 ν k z^2*R) := by unfold driftCost213; fun_prop
  have v := (c.tendsto 0).comp he
  simpa [rate213,b,Function.comp_def,driftCost213] using
    u.add ((v.const_mul 2).add (v.const_mul (2*B^2))).sqrt

include hn in
theorem bound213 (hb : 0<B) (small : budget) {x d : ℝ → X} (h : Time213 B x d)
    {R : ℝ} (r : (∫ t in (0:ℝ)..B,layerSize (x t)^2)≤R)
    (q : (∫ t in (0:ℝ)..B,layerSize (d t)^2)≤R) :
    ‖slabRead ν 1 ε B (fun t => Y (T (x t)))‖≤rate213 ν B k R ε n := by
  let D : X →L[ℝ] H := A-W
  have m := map_time213 D h
  have w := map_time213 W h
  have g := generator_cost213 p a s hn hb h
  have e := clock_replacement p zero_le_one a hn hb.le (Y₁:=A ∘ x) («W»:=W ∘ x) (E:=D ∘ d)
    w.cont m.cont m.vel m.diff
  have v {y : ℝ → X} (u : MemLp y 2 μ) (r : (∫ t in (0:ℝ)..B,layerSize (y t)^2)≤R) :
      timeEnergy n M B (Z ∘ y)≤(√(2*((k+2).factorial:ℝ)))^2*R ∧
      timeEnergy n M B (D ∘ y)≤driftCost213 ν k ε^2*R :=
    ⟨(energy213 hb.le u Z (grade_size213 p a s (show k+2≤k+4 by omega) small)).trans
      (mul_le_mul_of_nonneg_left r (sq_nonneg _)),
     (energy213 hb.le u D (drift_error213 p a s hn small)).trans
      (mul_le_mul_of_nonneg_left r (sq_nonneg _))⟩
  obtain ⟨z₁,e₁⟩ := v (segment_l2 hb.le h.cont) r
  obtain ⟨z₂,e₂⟩ := v h.vel q
  have eq (y : X) : Y (T y)=A y := (grade_eq213 p a s (T y)).symm
  simp_rw [eq]
  let u := slabRead ν 1 ε B (fun t => A (x t))
  let v₀ := slabRead ν 1 ε B (fun t => W (x t))
  change ‖u‖≤_
  unfold rate213
  refine (show ‖u‖≤‖v₀‖+‖u-v₀‖ by simpa using norm_add_le v₀ (u-v₀)).trans
    (add_le_add (Real.le_sqrt_of_sq_le (g.trans ?_)) (Real.le_sqrt_of_sq_le (e.trans ?_)))
  · gcongr
  · change 2*timeEnergy n M B (D ∘ x)+2*B^2*timeEnergy n M B (D ∘ d)≤_
    gcongr

end
end SlabHeat3D.EulerSum
