import SlabHeat3D.New218Point
import SlabHeat3D.New218Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {k : ℕ} {D₀ : ℝ}
variable (P Q : RealPoly211) (σ : Equiv.Perm (Fin (k+3))) (e : LegPair (k+3))
    (hit : latest196 σ e)
    (x v : ∀ n,3*ε n<ν^4 → ℝ → ComplexSlots (SlabCoord (Site n (m n))) (k+1))
    (h : ∀ᶠ n in atTop,∀ s,Curve218 B D₀ (x n s) (v n s))
local notation "U" => fun n s (t : ℝ) => NormedSpace.exp (t • drift214 (W n s) (ε n) P Q)

local notation "A" => fun n s => drift214 (W n s) (ε n) P Q

include scale hd aspect hit h in
/-- Each surviving label pair in (218) vanishes after the full time
integration. The d bound controls the tail uniformly in the moving
upper endpoint. At fixed t the translated curve meets (213) directly. -/
theorem ray_limit218 (hb : 0<B) (dp : 0≤D₀) {d : ℝ} (damp : 0≤d) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      ∫ t in Icc (0:ℝ) (B*n),read218 p (a n) s B (ray218 (W n s) (A n s) d σ e (x n s) t)
      else 0) atTop (𝓝 0) := by
  let f := fun n (t : ℝ) => if s : 3*ε n<ν^4 then
    read218 p (a n) s B (ray218 (W n s) (A n s) d σ e (x n s) t) else 0
  have damped (n : ℕ) (t : ℝ) (ht : 0≤t) (z : ℂ) :
      ‖Real.exp (-d*t/n) • z‖≤‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr damp) ht) (Nat.cast_nonneg _))
  have point (t : ℝ) (ht : 0<t) : Tendsto (fun n => f n t) atTop (𝓝 0) := by
    have q := full_clock218 p a scale hd aspect P Q σ e hit
      (fun n s r => x n s (r-t/n)) (fun n s r => v n s (r-t/n))
      (h.mono fun n j s => curve_shift218 (j s) ht.le) hb dp ht.le
    have z := q.norm
    rw [norm_zero] at z
    refine squeeze_zero_norm' ?_ z
    filter_upwards [fourth_boards p a scale] with n b
    obtain ⟨s,hn⟩ := b
    simp only [f,dif_pos s,ray_clock218 p (a n) s hn]
    exact damped n t ht.le _
  obtain ⟨L,_,op⟩ := fixed_bound211 (m:=m) p a scale P Q
  obtain ⟨E,C,ep,_,cp,dec⟩ := slab_position_decay p hb.le hd
  obtain ⟨S,_,sm⟩ := board190_scale a scale
  let b := |ℓ|+1
  have bp : 0≤b := by unfold b; positivity
  have sc : ∀ᶠ n : ℕ in atTop,(n:ℝ)*ε n^2≤b :=
    scale.eventually_le_const ((le_abs_self ℓ).trans_lt (lt_add_one _))
  obtain ⟨Z₀,zp,outer⟩ := outside_cost215 p P Q (b*B)
  let R := (1+1/ν)^2*2*(Real.exp (b*B*L)^(k+1)*(Z₀*(freshCost ν 1 C*D₀)))
  have rp : 0≤R := by
    have fp := fresh_cost_pos (ν:=ν) zero_le_one cp
    unfold R
    positivity
  have lim : Tendsto (fun n : ℕ => ∫ t in Icc (0:ℝ) (B*n),f n t) atTop (𝓝 0) := by
    refine clock_tail218 (mul_nonneg (show 0≤readCost218 B k from Real.sqrt_nonneg _) rp) ?_ point
    filter_upwards [fourth_boards p a scale,h,op,sm,growing_coupling_small ep S,sc,aspect,
      budget218 a scale ν k] with n u j o small tiny bn ar budget
    obtain ⟨s,hn⟩ := u
    simp only [f,dif_pos s]
    refine ⟨clock_cont218 p (a n) s hn B (ray_cont218 _ _ _ _ _ (curve_cont218 (j s))),?_⟩
    intro t ht
    have short : ε n^2*t≤b*B := (mul_le_mul_of_nonneg_left
      (ht.2.trans_eq (mul_comm B (n:ℝ))) (sq_nonneg _)).trans (window215 bn ⟨hb.le,le_rfl⟩)
    rw [ray_clock218 p (a n) s hn,mul_assoc (readCost218 B k)]
    refine (damped n t ht.1 _).trans (curve_clock218 p (a n) s hn hb.le budget
      (curve_shift218 (j s) ht.1)
      ((leg218 (W n s) σ e).comp (born218 (W n s) (U n s t) k))
      (mul_nonneg rp (mark_decay_pos ht.1).le) ?_)
    exact leg_decay218 p (a n) s P Q σ e hit ht.1 (mul_nonneg bp hb.le) cp zp short (o s)
      (fun r hr => dec n (m n) ar _ (a n) (tiny _ small) s r hr.1 (hr.2.trans ht.2))
      (outer n (m n) (a n) s t ht.1 short 0).1
  refine lim.congr' ?_
  filter_upwards [fourth_boards p a scale] with n u
  simp only [f,dif_pos u.1]

end
end SlabHeat3D.EulerSum
