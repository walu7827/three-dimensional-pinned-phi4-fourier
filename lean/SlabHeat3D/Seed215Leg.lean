import SlabHeat3D.Seed215Sum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ

open private mix215 from SlabHeat3D.Local215Pair

private theorem test_read215 (B : Mat) (h : ℝ) (e : MarkLayout k d) (σ : Sh) (c : C₂) (x : X) :
    read193 σ B h e c x=
      test194 e (rowMatrix192 B h (c 0)) (rowMatrix192 B h (c 1)) (σ 0) (σ 1) x := by
  funext u
  rw [read193,sum_two_coordinates]
  simp only [readWeight193,Fin.prod_univ_two,test194,rowMatrix192,mul_sum,mul_assoc,
    Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_mul]

/-- One P₀ leg in R24. On a marked slot sum the two components and
all displacements of that row only. On a free slot use the operator norm. -/
theorem leg_marks215 (w : RelativeStep → ℝ) (wp : ∀ v,0≤w v) (ws : Summable w)
    (hw : ∀ b a i v,|weight215 (outside215 W F) b a i v|≤w v)
    {h D L₀ : ℝ} (op : ‖F‖≤L₀) (dp : 0≤D)
    (e : MarkLayout k d) (x : X) (q : ∀ τ b,cLength (read193 τ W h e b x)≤D)
    (j : Fin k) (σ : Sh) (c : C₂) :
    cLength (read193 σ W h e c (leg194 F j x))≤max L₀ (2*∑' v,w v)*D := by
  let R := rowMatrix192 W h
  let S := (univ : Finset Bool) ×ˢ steps215 n M
  let a₀ := fun r (v : Bool × RelativeStep) i => weight215 (outside215 W F) (c r) v.1 (σ r i) v.2
  let τ := fun r (v : Bool × RelativeStep) => (σ r).trans (shift192 n M v.2)
  have expand (r : Fin 2) (i : I) (j : J) :
      (R (c r)*F) (σ r i) j=∑ v ∈ S,a₀ r v i*R v.1 (τ r v i) j := by
    unfold S
    rw [sum_product]
    exact read_expand215 p a s F (board_comm214 p a s P Q) h _ _ _
  have mass : (∑ v ∈ S,w v.2)≤max L₀ (2*∑' v,w v) := by
    refine le_trans ?_ (le_max_right ..)
    unfold S
    rw [sum_product,Fintype.sum_bool,two_mul]
    exact add_le_add (ws.sum_le_tsum _ (fun i _ => wp i)) (ws.sum_le_tsum _ (fun i _ => wp i))
  have bound (u v : Equiv.Perm I) (b f : Bool) :
      cLength (test194 e (R b) (R f) u v x)≤D := by
    have g := q ![u,v] ![b,f]
    rw [test_read215] at g
    exact g
  rw [test_read215]
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i with
  | inr i =>
    exact (free194 ..).trans (mul_le_mul (op.trans (le_max_left ..))
      (bound ..) (coeff_nonneg _) ((norm_nonneg _).trans (op.trans (le_max_left ..))))
  | inl r =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right mass dp)
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · rw [first194]
      have eq : test194 e (R (c 0)*F) (R (c 1)) (σ 0) (σ 1) x=
          fun u => ∑ v ∈ S,(a₀ 0 v u.2:ℂ)*test194 e (R v.1) (R (c 1)) (τ 0 v) (σ 1) x u := by
        funext u
        simp only [test194,expand,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
        rw [sum_comm (s:=S)]
        exact sum_congr rfl fun _ _ => sum_comm
      rw [eq]
      exact mix215 S (fun v => test194 e (R v.1) (R (c 1)) (τ 0 v) (σ 1) x)
        (fun v u => a₀ 0 v u.2) _ _ (fun _ _ _ => hw ..) (fun v _ => wp v.2) (fun _ _ => bound ..)
    · rw [last194]
      have eq : test194 e (R (c 0)) (R (c 1)*F) (σ 0) (σ 1) x=
          fun u => ∑ v ∈ S,(a₀ 1 v u.2:ℂ)*test194 e (R (c 0)) (R v.1) (σ 0) (τ 1 v) x u := by
        funext u
        simp only [test194,expand,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum,mul_assoc]
        rw [sum_comm (s:=S)]
        refine sum_congr rfl (fun _ _ => ?_)
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
      rw [eq]
      exact mix215 S (fun v => test194 e (R (c 0)) (R v.1) (σ 0) (τ 1 v) x)
        (fun v u => a₀ 1 v u.2) _ _ (fun _ _ _ => hw ..) (fun v _ => wp v.2) (fun _ _ => bound ..)

end
end SlabHeat3D.EulerSum
