import SlabHeat3D.Poly211Grid
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix Bool Bool ℂ

private theorem shift_norm211 (b : Bool) : ‖(shift211 b : G)‖≤2 := by
  refine (multiplier_norm205 zero_le_one _ (fun k =>
    (cosine211 b (gridPoint 0 k).2:ℂ) • (1:Mat)) (shift_action211 b) ?_).trans_eq (mul_one _)
  intro k i j
  have h (x : WaveCircle) : ‖(fourier 1 x).re‖≤1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  dsimp only
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split
  · rw [mul_one,Complex.norm_real]
    exact h _
  · simp

omit [NeZero M] in
private theorem shift_match211 (b : Bool) :
    Match205 phaseDepth205 phaseDepth205 0 (shift211 b : G) (shift211 b) := by
  refine ⟨fun i j h => ?_,fun _ _ _ => rfl⟩
  have u (v : I) (a : v.1=0) : phaseDepth205 (move211 v i)=phaseDepth205 i := by
    cases i <;> simp [phaseDepth205,depth205,site192,move211,energyIndex,packetSite,
      packetMomentum,a]
  have t : (transverse211 (n:=n) (M:=M) b).1=0 := by cases b <;> rfl
  have l : move211 (transverse211 b) i≠j := fun e => by
    have w := u _ t
    rw [e] at w
    omega
  have r : move211 (-transverse211 b) i≠j := fun e => by
    have w := u (-transverse211 b) (by rw [Prod.fst_neg,t,neg_zero])
    rw [e] at w
    omega
  simp [shift211,l,r]

set_option quotPrecheck false
local notation "S" => Sample205 ν 0
local notation "L" => comap (fun u : S => u.ε) (𝓝 0)
local notation "dₚ" => fun u : S => @phaseDepth205 u.n u.M
local notation "A" => fun u : S => (energyDriftMatrix
  (hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s))ᵀ
local notation "F" => fun u : S => (bareSpin (n:=u.n) (M:=u.M) ν)ᵀ

private theorem shift_approx211 (b : Bool) :
    Approx205 L dₚ dₚ (fun _ => shift211 b) (fun _ => shift211 b) :=
  approx_exact205 2 (by norm_num) 0 (Eventually.of_forall fun _ =>
    ⟨shift_match211 b,shift_norm211 b,shift_norm211 b⟩)

private theorem eval_approx211 (P : RealPoly211) :
    Approx205 L dₚ dₚ (fun u => P.board (A u)) (fun u => P.board (F u)) := by
  induction P with
  | const r => exact one_approx205.scale (fun _ => r) ‖r‖ (norm_nonneg _) (fun _ => le_rfl)
  | energy =>
    have t := drift_approx205 (ν:=ν) (R:=0)
    simpa only [neg_one_smul] using
      (t.mul t).scale (fun _ => -1) 1 zero_le_one (fun _ => by norm_num)
  | first => exact shift_approx211 false
  | second => exact shift_approx211 true
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

/-- Fix the polynomial before the width in (204). This applies to
both P₀ in (211) and the independently chosen P in (214). -/
theorem board_approx211 (P Q : RealPoly211) :
    Approx205 L dₚ dₚ (fun u => board211 P Q (A u)) (fun u => board211 P Q (F u)) :=
  (eval_approx211 P).add ((eval_approx211 Q).mul drift_approx205)

end
end SlabHeat3D.EulerSum
