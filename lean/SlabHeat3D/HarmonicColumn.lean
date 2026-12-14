import SlabHeat3D.ReflectedConvolution

/-! # M3, Lemma st-symbol: the harmonic column and the slab inverse

Paper (end of the proof of Lemma st-symbol): "`K^{-1}` satisfies the same
reflection formula. The normal kernel of the harmonic column inverse in
each mode is nonnegative (Neumann series around `aI`), and at the first
layer the extra mirror image at distance one contributes at least `1/a²`."

In a transverse mode the harmonic stiffness is `aI+P`, `a>2`. On the
column `ℤ` its inverse is the even kernel `G(m)=r^{|m|}/(r^{-1}-r)` with
`r+r^{-1}=a`, `0<r<1`: `aG(m)-G(m-1)-G(m+1)=δ_{m0}`. The slab inverse is
its reflected periodization `R_G` (`reflMat`). All images are
nonnegative, so `(aI+P)^{-1}_{ii}-G(0) ≥ G(2i+1) ≥ 0`, and at the first
layer `≥ G(1) ≥ 1/a²`.
-/

namespace SlabHeat3D
open Real Finset Matrix

noncomputable section

/-- `r=(a-√(a²-4))/2`. -/
def colRoot (a : ℝ) : ℝ := (a-√(a^2-4))/2

variable {a : ℝ}

theorem colRoot_props (ha : 2<a) :
    0<colRoot a ∧ colRoot a<1 ∧ colRoot a^2-a*colRoot a+1=0 := by
  have d0 : 0<a^2-4 := by nlinarith
  have sq := Real.sq_sqrt d0.le
  have sp := Real.sqrt_pos.mpr d0
  have lt : √(a^2-4)<a := by
    rw [Real.sqrt_lt' (by linarith)]; linarith
  have gt : a-2<√(a^2-4) := by
    rw [Real.lt_sqrt (by linarith)]; nlinarith
  unfold colRoot
  refine ⟨by linarith,by linarith,by nlinarith⟩

/-- The column kernel `G(m)=r^{|m|}/(r^{-1}-r)`. -/
def colKernel (a : ℝ) (m : ℤ) : ℝ := colRoot a^m.natAbs/(1/colRoot a-colRoot a)

theorem colKernel_even (m : ℤ) : colKernel a (-m)=colKernel a m := by
  simp [colKernel,Int.natAbs_neg]

theorem colDen_pos (ha : 2<a) : 0<1/colRoot a-colRoot a := by
  obtain ⟨r0,r1,_⟩ := colRoot_props ha
  have : colRoot a<1/colRoot a := by
    rw [lt_div_iff₀ r0]; nlinarith
  linarith

theorem colKernel_nonneg (ha : 2<a) (m : ℤ) : 0 ≤ colKernel a m := by
  have := (colRoot_props ha).1; have := colDen_pos ha
  unfold colKernel; positivity

/-- **The column equation** `aG(m)-G(m-1)-G(m+1)=δ_{m0}`. -/
theorem colKernel_eq (ha : 2<a) (m : ℤ) :
    a*colKernel a m-colKernel a (m-1)-colKernel a (m+1)=if m=0 then 1 else 0 := by
  obtain ⟨r0,_,rq⟩ := colRoot_props ha
  have D := colDen_pos ha
  unfold colKernel
  set r := colRoot a
  set Dn := 1/r-r with hDn
  rcases lt_trichotomy m 0 with h|h|h
  · rw [if_neg h.ne]
    have e1 : (m-1).natAbs=(m+1).natAbs+2 := by omega
    have e2 : m.natAbs=(m+1).natAbs+1 := by omega
    rw [e1,e2]
    linear_combination (-(r^(m+1).natAbs/Dn))*rq
  · subst h; simp only [if_true]
    simp only [Int.natAbs_zero,pow_zero,zero_sub,Int.natAbs_neg,Int.natAbs_one,pow_one,zero_add]
    have k : a*(1/Dn)-r/Dn-r/Dn=(a-2*r)/Dn := by ring
    rw [k,div_eq_one_iff_eq D.ne',hDn]
    have : a=r+1/r := by field_simp; nlinarith
    rw [this]; ring
  · rw [if_neg h.ne']
    have e1 : m.natAbs=(m-1).natAbs+1 := by omega
    have e2 : (m+1).natAbs=(m-1).natAbs+2 := by omega
    rw [e2,e1]
    linear_combination (-(r^(m-1).natAbs/Dn))*rq

theorem colKernel_summable (ha : 2<a) : Summable (fun m => |colKernel a m|) := by
  obtain ⟨r0,r1,_⟩ := colRoot_props ha
  have D := colDen_pos ha
  have g : Summable (fun k : ℕ => colRoot a^k/(1/colRoot a-colRoot a)) :=
    (summable_geometric_of_lt_one r0.le r1).div_const _
  refine Summable.of_nat_of_neg ?_ ?_
  · refine g.congr fun k => ?_
    rw [abs_of_nonneg (colKernel_nonneg ha _),colKernel]; simp
  · refine g.congr fun k => ?_
    rw [abs_of_nonneg (colKernel_nonneg ha _),colKernel]; simp

/-! ### The slab inverse -/

variable {N : ℕ}

/-- `R_G` extended to all rows `i ∈ ℤ`. -/
def reflExt (c : ℤ → ℝ) (N : ℕ) (i : ℤ) (j : Fin N) : ℝ :=
  ∑' m : ℤ,(c (i-j+2*N*m)+c (i+j+1+2*N*m))

theorem summable_two [NeZero N] {c : ℤ → ℝ} (hc : Summable c) (x y : ℤ) :
    Summable (fun m : ℤ => c (x+2*N*m)+c (y+2*N*m)) :=
  (summable_shift hc x (by have := NeZero.ne N; positivity)).add
    (summable_shift hc y (by have := NeZero.ne N; positivity))

/-- **`(aI+P)R_G=I`.** -/
theorem slab_inverse [NeZero N] (ha : 2<a) :
    (a • (1 : Matrix (Fin N) (Fin N) ℝ)+pathMatrix N)*reflMat (colKernel a) N=1 := by
  have hcs : Summable (colKernel a) := (colKernel_summable ha).of_abs
  have N0 : (N:ℤ) ≠ 0 := by have := NeZero.ne N; exact_mod_cast this
  ext i j
  set y : ℤ → ℝ := fun l => reflExt (colKernel a) N l j
  -- the two reflection conditions
  have hl : y (-1)=y 0 := by
    simp only [y,reflExt]
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [Equiv.neg_apply]
    rw [add_comm]; congr 1
    · rw [← colKernel_even]; congr 1; ring
    · rw [← colKernel_even]; congr 1; ring
  have hr : y N=y ((N:ℤ)-1) := by
    simp only [y,reflExt]
    rw [← (Equiv.subLeft (-1:ℤ)).tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [Equiv.subLeft_apply]
    rw [add_comm]; congr 1
    · rw [← colKernel_even]; congr 1; ring
    · rw [← colKernel_even]; congr 1; ring
  have col : (fun k : Fin N => reflMat (colKernel a) N k j)=slabVec N y := by
    funext k; simp [slabVec,y,reflExt,reflMat]
  have step : ((a • (1 : Matrix (Fin N) (Fin N) ℝ)+pathMatrix N)*reflMat (colKernel a) N) i j=
      a*y i-y ((i:ℤ)-1)-y ((i:ℤ)+1) := by
    have := congrFun (congrArg (fun v => (a • (1 : Matrix (Fin N) (Fin N) ℝ)+pathMatrix N) *ᵥ v) col) i
    simp only at this
    rw [Matrix.mul_apply]
    rw [show (∑ k,(a • (1 : Matrix (Fin N) (Fin N) ℝ)+pathMatrix N) i k*reflMat (colKernel a) N k j)=
      ((a • (1 : Matrix (Fin N) (Fin N) ℝ)+pathMatrix N) *ᵥ (fun k => reflMat (colKernel a) N k j)) i from rfl,
      this,Matrix.add_mulVec,Pi.add_apply,pathMatrix_mulVec y hl hr i,Matrix.smul_mulVec,
      Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul]
    simp only [slabVec,y]; ring
  rw [step]
  simp only [y,reflExt]
  set x1 : ℤ := (i:ℤ)-j
  set x2 : ℤ := (i:ℤ)+j+1
  have s1 (d : ℤ) := summable_two (N:=N) hcs (x1+d) (x2+d)
  have e0 : (∑' m : ℤ,(colKernel a (((i:ℤ)-1)-j+2*N*m)+colKernel a (((i:ℤ)-1)+j+1+2*N*m)))=
      ∑' m : ℤ,(colKernel a (x1-1+2*N*m)+colKernel a (x2-1+2*N*m)) := by
    congr 1; funext m; simp only [x1,x2]; ring_nf
  have e2 : (∑' m : ℤ,(colKernel a (((i:ℤ)+1)-j+2*N*m)+colKernel a (((i:ℤ)+1)+j+1+2*N*m)))=
      ∑' m : ℤ,(colKernel a (x1+1+2*N*m)+colKernel a (x2+1+2*N*m)) := by
    congr 1; funext m; simp only [x1,x2]; ring_nf
  have e00 : (∑' m : ℤ,(colKernel a ((i:ℤ)-j+2*N*m)+colKernel a ((i:ℤ)+j+1+2*N*m)))=
      ∑' m : ℤ,(colKernel a (x1+0+2*N*m)+colKernel a (x2+0+2*N*m)) := by simp [x1,x2]
  push_cast at e0 e2 e00 ⊢
  rw [e0,e2,e00,← tsum_mul_left,← (s1 0).mul_left a |>.tsum_sub (summable_two (N:=N) hcs (x1-1) (x2-1)),
    ← ((s1 0).mul_left a |>.sub (summable_two (N:=N) hcs (x1-1) (x2-1))).tsum_sub (s1 1)]
  have term (m : ℤ) : a*(colKernel a (x1+0+2*N*m)+colKernel a (x2+0+2*N*m))-
      (colKernel a (x1-1+2*N*m)+colKernel a (x2-1+2*N*m))-
      (colKernel a (x1+1+2*N*m)+colKernel a (x2+1+2*N*m))=
      (if x1+2*N*m=0 then 1 else 0)+(if x2+2*N*m=0 then 1 else 0) := by
    rw [← colKernel_eq ha,← colKernel_eq ha]
    simp only [add_zero]; ring_nf
  simp_rw [term]
  have hi := i.isLt; have hj := j.isLt
  have z2 (m : ℤ) : x2+2*N*m ≠ 0 := by
    simp only [x2]; intro h
    rcases lt_or_ge m 0 with hm|hm
    · have : 2*(N:ℤ)*m ≤ -2*N := by nlinarith
      omega
    · have : 0 ≤ 2*(N:ℤ)*m := by positivity
      omega
  simp only [z2,if_false,add_zero]
  rw [tsum_eq_single 0]
  · simp only [mul_zero,add_zero,x1,Matrix.one_apply,sub_eq_zero,Nat.cast_inj,Fin.val_inj]
  · intro m hm
    rw [if_neg]
    simp only [x1]; intro h
    rcases lt_or_gt_of_ne hm with hm|hm
    · have : 2*(N:ℤ)*m ≤ -2*N := by nlinarith
      omega
    · have : 2*(N:ℤ) ≤ 2*(N:ℤ)*m := by nlinarith
      omega

/-- **The mirror images are nonnegative and the first layer gains `≥ 1/a²`.** -/
theorem slab_inverse_diag [NeZero N] (ha : 2<a) (i : Fin N) :
    colKernel a (2*(i:ℕ)+1) ≤ reflMat (colKernel a) N i i-colKernel a 0 ∧
      1/a^2 ≤ colKernel a 1 := by
  have hcs : Summable (colKernel a) := (colKernel_summable ha).of_abs
  have N0 : (0:ℤ)<N := by have := NeZero.ne N; omega
  have s := summable_two (N:=N) hcs ((i:ℤ)-i) ((i:ℤ)+i+1)
  constructor
  · rw [reflMat,s.tsum_eq_add_tsum_ite 0]
    simp only [mul_zero,add_zero,sub_self]
    have : 0 ≤ ∑' m : ℤ,(if m=0 then 0 else colKernel a (0+2*N*m)+colKernel a ((i:ℤ)+i+1+2*N*m)) :=
      tsum_nonneg fun m => by
        split_ifs
        · exact le_rfl
        · exact add_nonneg (colKernel_nonneg ha _) (colKernel_nonneg ha _)
    have e : ((i:ℕ):ℤ)+((i:ℕ):ℤ)+1=2*((i:ℕ):ℤ)+1 := by ring
    rw [e] at this ⊢
    simp only [zero_add] at this ⊢
    linarith
  · obtain ⟨r0,r1,rq⟩ := colRoot_props ha
    have D := colDen_pos ha
    have rge : 1/a ≤ colRoot a := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    unfold colKernel
    simp only [Int.natAbs_one,pow_one]
    rw [le_div_iff₀ D]
    have : 1/a^2*(1/colRoot a-colRoot a) ≤ 1/a^2*(1/colRoot a) := by
      have : 0 ≤ 1/a^2 := by positivity
      nlinarith
    have : 1/a^2*(1/colRoot a)=(1/a)*(1/a)/colRoot a := by field_simp
    have : (1/a)*(1/a)/colRoot a ≤ colRoot a := by
      rw [div_le_iff₀ r0]
      exact mul_le_mul rge rge (by positivity) r0.le
    linarith

end
end SlabHeat3D
