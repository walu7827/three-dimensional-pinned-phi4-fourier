import SlabHeat3D.Polar207Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
/-- At fixed frequency both the off-diagonal pairing in (207) and the
full local-to-diagonal pairing needed in (210) vanish on (201) data. -/
theorem point207 (hb : 0<B) (η b : ℝ) {L δ : ℝ} (lp : 0≤L) (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (k : ℕ) (h : Fin (k+1))
      (x : ComplexSlots (J n) (k+1)),
      dualEstimate201 (n:=n) (M:=m n) p (a n) s B η k L →
      tensorEstimate201 (W n s) η x b →
      ‖bracket196 p (a n) s B η (leg194 (infiniteBoard205 ν-D206 ν) h x)‖<δ ∧
      ‖bracket196 p (a n) s B η (leg194 (localMatrix203 (W n s) B-D206 ν) h x)‖<δ := by
  obtain ⟨C,cp,c⟩ := symbol_bound206 (exchange_cont206 p) (exchange_real206 p)
  let e := δ/4/(L+1)
  have ep : 0<e := by unfold e; positivity
  have le : L*e<δ/4 := by
    have z : e*(L+1)=δ/4 := div_mul_cancel₀ _ (by positivity)
    linarith only [ep,z]
  have t : Tendsto (fun n : ℕ => 2*((Real.sqrt n)⁻¹+|η/n|)*(L*(C*b))) atTop (𝓝 0) := by
    have u := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have v : Tendsto (fun n : ℕ => η/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ((u.add v.abs).const_mul 2).mul_const (L*(C*b))
  filter_upwards [eventually_gt_atTop 0,t.eventually_lt_const (half_pos hδ),
    comm_limit207 (m:=m) p a scale η b ep,board_limit205 p a scale hd aspect hb η b ep]
    with n hn q w z s k h x hx hy
  have off := pair_bound207 p (a n) s hn hb.le η h x lp cp (c n (m n)) hx hy (w s k h x hy).le
  have small := (hx (leg194 (localMatrix203 (W n s) B-infiniteBoard205 ν) h x)).1.trans
    (mul_le_mul_of_nonneg_left (z s k h x hy).le lp)
  refine ⟨off.trans_lt (by linarith only [q,le,hδ]),?_⟩
  have eq : localMatrix203 (W n s) B-D206 ν=
      (localMatrix203 (W n s) B-infiniteBoard205 ν)+(infiniteBoard205 ν-D206 ν) := by abel
  rw [eq,show ∀ A F,leg194 (A+F) h x=leg194 A h x+leg194 F h x from
    fun _ _ => (mark204 h x).map_add _ _,bracket_grade207 p (a n) s hn hb.le,map_add,
    ←bracket_grade207 p (a n) s hn hb.le,←bracket_grade207 p (a n) s hn hb.le]
  exact (norm_add_le _ _).trans_lt ((add_le_add small off).trans_lt (by linarith only [q,le]))

include scale hd aspect in
/-- Frequency domination uses the first bound of (201) only. -/
theorem local_norm207 (hb : 0<B) :
    ∃ K : ℝ,0≤K ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      ‖localMatrix203 (W n s) B-D206 ν‖≤K := by
  obtain ⟨C,cp,i,v⟩ := r22_kernel_decay (B:=B) p a scale hd aspect (by linarith)
  obtain ⟨A,ap,d⟩ := symbol_bound206 (diagonal_cont206 p) (diagonal_real206 p)
  let f := fun t : ℝ => C*(1+t)^(-((7:ℝ)/6))
  refine ⟨6*C+6*|∫ t in Ioi (0:ℝ),f t|+A,by positivity,?_⟩
  filter_upwards [v] with n u s
  obtain ⟨_,g,w⟩ := u
  have b := open_tail205 p (a n) s le_rfl i (fun t ht => by positivity) w
  rw [localMatrix203,integral_Icc_eq_integral_Ioc]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (d n (m n)))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact add_le_add (mul_le_mul_of_nonneg_left g (by norm_num))
    (mul_le_mul_of_nonneg_left (b.trans (le_abs_self _)) (by norm_num))

end
end SlabHeat3D.EulerSum
