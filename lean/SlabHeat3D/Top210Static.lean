import SlabHeat3D.Top210Sum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (B : ℝ)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)
local notation "Y" => fun η => layerY U R₀ (w₀ η)
local notation "O" => physicalGrade p zero_le_one a U
local notation "S₀" => fun η => sourceRead (M:=M) ν 1 ε (B*n) (η/n)

/-- The static one-body term costs the degree times the matrix norm.
Apply (183) before taking the last source pairing. -/
theorem static_bound210 {i : ℕ} (hn : 0<n) (hb : 0≤B) {c C D : ℝ}
    (control : LayerControl U D c) (sch : SourceSchedule R₀ (fun _ => 1) D (i+2))
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((2*(i+1)+4:ℕ):ℝ)+1)^4)≤1/10)
    (mat : ‖old203 U ν ε (i+1)‖≤C) (η : ℝ) (x : ComplexSlots J 2) :
    let k := 2*(i+1)+4
    ‖static210 p a s B η x (i+1)‖≤
      ε^(i+2)*(readCost196 B k*((k:ℝ)*(C*(layerFactor c (i+2)*
        (laterProduct R₀ (i+2)*(timeSize (R₀ 0) (fun _ => 1)*layerSize x)))))) := by
  intro k
  let A := old203 U ν ε (i+1)
  let y := Y η x (i+2)
  let v := slots203 y A
  have eq : shiftMap199 (star194 U ν ε) U y=v := by
    have e := old_eq203 p a s (i+1) y
    rw [if_neg (Nat.succ_ne_zero i)] at e
    exact e.symm
  have deg : layerPred (i+2)+1=k := incoming_degree (i+1)
  have h := read_bound199 p a s hn hb η (k:=layerPred (i+2)) (by rw [deg]; exact sm) v
  rw [congrArg (readCost196 B) deg] at h
  have u := (control R₀ (w₀ η) x (i+2) 1 sch.positive zero_lt_one (sch.windows _) sch.total).1
  rw [(first_weight_sizes R₀ _ _).1] at u
  have b : layerSize v≤(k:ℝ)*(C*layerSize y) := by
    refine (sum_size198 _).trans ((sum_le_sum fun t _ =>
      (leg_size202 A t y).trans (mul_le_mul_of_nonneg_right mat (layer_size_nonneg _))).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,congrArg (Nat.cast (R:=ℝ)) deg]
  have cp := (norm_nonneg _).trans mat
  simp only [static210,Nat.succ_ne_zero,↓reduceIte,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg a]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a _)
  change ‖S₀ η (O (shiftMap199 (star194 U ν ε) U y))‖≤_
  rw [eq]
  exact h.trans (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (layer_size_nonneg _)).trans u) cp)
    (Nat.cast_nonneg _))) (by unfold readCost196; positivity))

end
end SlabHeat3D.EulerSum
