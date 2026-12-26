import SlabHeat3D.M4ObsNorm
import SlabHeat3D.M4Concrete

/-!
# M4: a grade of the test read against a tensor

technical.tex, (weak): every error of the microscopic equation is a tensor `Y` of some degree
`j=2k+2`, read by the top coefficient `h_k` of the test grade `Π_{k+1}x=O_jh_k`. Its reading is
`j!\langle h_k,E_kY\rangle`. The Gram identity gives `‖O_jh‖^2\ge j!(1-εr)|h|^2`
(`slotObs_norm_sq_ge`), and `‖Π_lx‖\le e^{cl}‖x‖_-` (`grV_le_lamI`), so
`|j!\langle h_k,E_kY\rangle|\le\sqrt2(1+εr)e^{c(k+1)}‖x‖_-\sqrt{j!}|Y|` (`read_grade_le`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate InnerProductSpace

variable {n M i : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

theorem abs_sum_mul_re_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (w : ι → ℂ) :
    |∑ t,a t*(w t).re| ≤ Real.sqrt (∑ t,a t^2)*cLength w := by
  rw [abs_le]; constructor
  · have h := sum_mul_re_le (fun t => -a t) w
    simp only [neg_mul,sum_neg_distrib,neg_sq] at h; linarith
  · exact sum_mul_re_le a w

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

include hν hg he in
/-- **Lower Gram bound.** `‖O_jh‖^2\ge j!(1-εr)|h|^2`. -/
theorem slotObs_norm_sq_ge {r : ℝ} {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U ν g ε r O E Q)
    {a : SlotArray J (2*i+2)} (ha : SlotSymmetric a) :
    ((2*i+2).factorial:ℝ)*(1-ε*r)*∑ t,a t^2 ≤ ‖(slotObservable hν hg he (d:=2*i) U a).val‖^2 := by
  rw [← real_inner_self_eq_norm_sq,real_gram_pair hν hg he hD ha ha]
  have hf : (0:ℝ) ≤ ((2*i+2).factorial:ℝ) := Nat.cast_nonneg _
  have hsplit : ∑ t,a t*((E (symC a ha)).val t).re =
      ∑ t,a t^2+∑ t,a t*(((E (symC a ha)).val-(symC a ha).val) t).re := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_
    simp only [Pi.sub_apply,Complex.sub_re,symC,cSlots,Complex.ofReal_re]; ring
  have hcs := abs_sum_mul_re_le a ((E (symC a ha)).val-(symC a ha).val)
  have hnear := hD.near (symC a ha)
  have hL : cLength (symC a ha).val=Real.sqrt (∑ t,a t^2) := cLength_cSlots_sq a
  rw [hL] at hnear
  have hS : Real.sqrt (∑ t,a t^2)*Real.sqrt (∑ t,a t^2)=∑ t,a t^2 :=
    Real.mul_self_sqrt (sum_nonneg fun t _ => sq_nonneg _)
  have h2 : -(ε*r*∑ t,a t^2) ≤ ∑ t,a t*(((E (symC a ha)).val-(symC a ha).val) t).re := by
    have h3 : Real.sqrt (∑ t,a t^2)*cLength ((E (symC a ha)).val-(symC a ha).val) ≤ ε*r*∑ t,a t^2 := by
      calc Real.sqrt (∑ t,a t^2)*cLength ((E (symC a ha)).val-(symC a ha).val)
          ≤ Real.sqrt (∑ t,a t^2)*(ε*r*Real.sqrt (∑ t,a t^2)) :=
            mul_le_mul_of_nonneg_left hnear (Real.sqrt_nonneg _)
        _ = ε*r*(Real.sqrt (∑ t,a t^2)*Real.sqrt (∑ t,a t^2)) := by ring
        _ = ε*r*∑ t,a t^2 := by rw [hS]
    have := (abs_le.1 (hcs.trans h3)).1; linarith
  rw [hsplit]
  calc ((2*i+2).factorial:ℝ)*(1-ε*r)*∑ t,a t^2=((2*i+2).factorial:ℝ)*(∑ t,a t^2+-(ε*r*∑ t,a t^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hf

include hν hg he in
/-- **A grade of the test read against a tensor.** If `O_jh` has norm `≤N` and `εr\le1/2`, then
`|j!\langle h,E\,Y\rangle|\le\sqrt2(1+εr)N\sqrt{j!}|Y|`. -/
theorem read_grade_le {r : ℝ} {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U ν g ε r O E Q) (hεr0 : 0 ≤ ε*r) (hεr : ε*r ≤ 1/2)
    {h : SlotArray J (2*i+2)} (hh : SlotSymmetric h) {N : ℝ}
    (hN : ‖(slotObservable hν hg he (d:=2*i) U h).val‖ ≤ N)
    {Y : SlotArray J (2*i+2)} (hY : SlotSymmetric Y) :
    |((2*i+2).factorial:ℝ)*∑ t,h t*((E (symC Y hY)).val t).re| ≤
      Real.sqrt 2*(1+ε*r)*N*(Real.sqrt ((2*i+2).factorial:ℝ)*Real.sqrt (∑ t,Y t^2)) := by
  set jf : ℝ := ((2*i+2).factorial:ℝ) with hjf
  have hjf0 : 0 < jf := by rw [hjf]; exact_mod_cast Nat.factorial_pos _
  have hlow := slotObs_norm_sq_ge hν hg he hD hh
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  -- `|h|\le\sqrt{2/j!}N`
  have hh2 : jf*∑ t,h t^2 ≤ 2*N^2 := by
    have h1 : jf*(1/2)*∑ t,h t^2 ≤ jf*(1-ε*r)*∑ t,h t^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hjf0.le) (sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : ‖(slotObservable hν hg he (d:=2*i) U h).val‖^2 ≤ N^2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
    linarith
  have hsh : Real.sqrt jf*Real.sqrt (∑ t,h t^2) ≤ Real.sqrt 2*N := by
    rw [← Real.sqrt_mul hjf0.le,← Real.sqrt_sq hN0,← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hh2
  -- `|EY|\le(1+εr)|Y|`
  have hnear := hD.near (symC Y hY)
  have hLY : cLength (symC Y hY).val=Real.sqrt (∑ t,Y t^2) := cLength_cSlots_sq Y
  have hEY : cLength (E (symC Y hY)).val ≤ (1+ε*r)*Real.sqrt (∑ t,Y t^2) := by
    have htri : cLength (E (symC Y hY)).val ≤ cLength ((E (symC Y hY)).val-(symC Y hY).val)+
        cLength (symC Y hY).val := by
      have := norm_add_le (WithLp.toLp 2 ((E (symC Y hY)).val-(symC Y hY).val) : EuclideanSpace ℂ _)
        (WithLp.toLp 2 (symC Y hY).val)
      simp only [EuclideanSpace.norm_eq] at this
      unfold cLength cMass
      convert this using 2 <;> simp
    rw [hLY] at hnear htri; nlinarith
  have hcs := abs_sum_mul_re_le h (E (symC Y hY)).val
  rw [abs_mul,abs_of_pos hjf0]
  have hsq : jf=Real.sqrt jf*Real.sqrt jf := (Real.mul_self_sqrt hjf0.le).symm
  calc jf*|∑ t,h t*((E (symC Y hY)).val t).re|
      ≤ jf*(Real.sqrt (∑ t,h t^2)*((1+ε*r)*Real.sqrt (∑ t,Y t^2))) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hEY (Real.sqrt_nonneg _))) hjf0.le
    _ = (Real.sqrt jf*Real.sqrt (∑ t,h t^2))*((1+ε*r)*(Real.sqrt jf*Real.sqrt (∑ t,Y t^2))) := by
        nth_rewrite 1 [hsq]; ring
    _ ≤ (Real.sqrt 2*N)*((1+ε*r)*(Real.sqrt jf*Real.sqrt (∑ t,Y t^2))) :=
        mul_le_mul_of_nonneg_right hsh (by positivity)
    _ = _ := by ring


local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "GR" => grV (n:=n) (M:=M) hν hg he
local notation "LAMI" => lamInvV (n:=n) (M:=M) hν hg he

/-- `‖Π_lx‖\le e^{cl}‖x‖_-`. -/
theorem grV_le_lamI (m : ℕ) (c : ℝ) (l : Fin (m+2)) (x : PS (2*(m+1))) :
    ‖GR m l x‖ ≤ Real.exp (c*(l:ℕ))*‖LAMI m c x‖ := by
  haveI := polySpace_complete (n:=n) (M:=M) hν hg he (2*(m+1))
  have hL : LAMI m c x=∑ b : Fin (m+2),(Real.exp (c*((b:ℕ):ℝ)))⁻¹ • GR m b x := by
    unfold lamInvV gradeWeight
    simp only [ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.coe_smul',Pi.smul_apply]
  have e : GR m l (LAMI m c x)=(Real.exp (c*(l:ℕ)))⁻¹ • GR m l x := by
    rw [hL,map_sum]
    simp_rw [map_smul]
    rw [Finset.sum_eq_single l]
    · congr 1
      have := congrArg (fun T => T x) (grV_idem hν hg he m l)
      simpa using this
    · intro b _ hb
      have := congrArg (fun T => T x) (grV_orth hν hg he m l b (Ne.symm hb))
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply] at this
      rw [this,smul_zero]
    · simp
  have hp : ‖GR m l (LAMI m c x)‖ ≤ ‖LAMI m c x‖ := by
    set y := LAMI m c x
    have h1 : ‖GR m l y‖^2=inner ℝ (GR m l y) y := by
      have ha := ContinuousLinearMap.adjoint_inner_left (GR m l) y (GR m l y)
      rw [grV_adj] at ha
      have hi2 : GR m l (GR m l y)=GR m l y := by
        have := congrArg (fun T => T y) (grV_idem hν hg he m l); simpa using this
      rw [hi2] at ha
      rw [← real_inner_self_eq_norm_sq,← ha]
    have h2 := real_inner_le_norm (GR m l y) y
    have h3 := norm_nonneg (GR m l y)
    have h4 := norm_nonneg y
    nlinarith
  have hx : GR m l x=Real.exp (c*(l:ℕ)) • GR m l (LAMI m c x) := by
    rw [e,smul_smul,mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul]
  rw [hx,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
end
end SlabHeat3D
