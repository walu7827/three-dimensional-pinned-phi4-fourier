import SlabHeat3D.M4Ret2Corr

/-!
# M4, (P2): the commutator of an exponentially local matrix with a position factor

directional.tex (P2): "commuting fixed smooth position multipliers costs `n^{-1}e^{CT_*}`". For a matrix
with `|P_{xz}|≤L_re^{-t d_{tor}(x,z)}` and an `L`-Lipschitz position factor bounded by `G`,
`|⟨u,[g,P]w⟩|≤L_rC_t((LR/n+2Ge^{-tR/2})\frac12(‖u‖^2+‖w‖^2)+G(‖E_Ru‖^2+‖E_Rw‖^2))` (`comm_exp`): steps of
normal length at most `R` cost `LR/n`, longer ones `e^{-tR/2}`, and the periodic steps through the
closed normal direction join two face bands. This is the exponential-kernel form of `comm_trig`,
used for `[J,φ]` in the second line of le:dir-return.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Fin.CommRing

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- A short torus step is a short normal step or joins two face bands. -/
theorem near_of_steps {R : ℕ} (hR : 2*R<n+1) {x z : J} (h : torusSteps (jSite x) (jSite z) ≤ R) :
    Near R x z := by
  have h1 : (zN (jSite z-jSite x).1).valMinAbs.natAbs ≤ R := le_trans (by unfold torusSteps tnorm; omega) h
  set d := (jSite z-jSite x).1
  have hk : |(-(zN d).valMinAbs)| ≤ (R:ℤ) := by
    rw [abs_neg,Int.abs_eq_natAbs]; exact_mod_cast h1
  have e : (((zN d).valMinAbs : ℤ) : Fin (n+1))=d := ZMod.coe_valMinAbs (zN d)
  have hb : (jSite z).1=(jSite x).1-((-(zN d).valMinAbs : ℤ):Fin (n+1)) := by
    rw [Int.cast_neg,e,sub_neg_eq_add]
    simp only [d,Prod.fst_sub]; abel
  exact fin_step_cases hR _ _ _ hk hb

/-- **The commutator with an exponentially local matrix.** -/
theorem comm_exp {R : ℕ} (hR : 2*R<n+1) {P : Matrix J J ℝ} {Lr t : ℝ} (hLr : 0 ≤ Lr) (ht : 0<t)
    (hP : ∀ x z,|P x z| ≤ Lr*Real.exp (-t*torusSteps (jSite x) (jSite z)))
    {g : ℝ → ℝ} {L G : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G)
    (hgL : ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g x-g y| ≤ L*|x-y|) (hG : ∀ x ∈ Set.Icc (0:ℝ) 1,|g x| ≤ G)
    (u w : J → ℝ) :
    |bil (posJ g*P-P*posJ g) u w| ≤ Lr*(2*(2*(1+1/(t/2)))^3)*
      ((L*R/n+2*G*Real.exp (-(t/2)*R))*(1/2)*(∑ x,u x^2+∑ x,w x^2)+G*(bil (faceBand R) u u+bil (faceBand R) w w)) := by
  set F := fInd (n:=n) (M:=M) R
  set a := L*R/n+2*G*Real.exp (-(t/2)*R)
  set e : J → J → ℝ := fun x z => Real.exp (-(t/2)*torusSteps (jSite x) (jSite z))
  set Cs := 2*(2*(1+1/(t/2)))^3
  have ht2 : 0<t/2 := by linarith
  have F0 := fInd_nonneg (n:=n) (M:=M) R
  have e0 : ∀ x z,0 ≤ e x z := fun x z => (Real.exp_pos _).le
  have ha0 : 0 ≤ L*R/n := by positivity
  have hE0 : 0 ≤ 2*G*Real.exp (-(t/2)*R) := by positivity
  have entry : ∀ x z,|(posJ g*P-P*posJ g : Matrix J J ℝ) x z| ≤ Lr*e x z*(a+2*G*(F x*F z)) := by
    intro x z
    rw [posJ_diag,sub_apply,diagonal_mul,mul_diagonal,mul_comm (P x z),← sub_mul,abs_mul]
    have hd2 : |g ((lay x:ℝ)/n)-g ((lay z:ℝ)/n)| ≤ 2*G := by
      have := abs_sub (g ((lay x:ℝ)/n)) (g ((lay z:ℝ)/n))
      have := hG _ (lay_div_mem x); have := hG _ (lay_div_mem z)
      linarith
    have hFF : 0 ≤ F x*F z := mul_nonneg (F0 x) (F0 z)
    set s : ℝ := (torusSteps (jSite x) (jSite z) : ℝ)
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    have hes : Real.exp (-t*s) ≤ e x z := Real.exp_le_exp.mpr (by nlinarith)
    have hP' : |P x z| ≤ Lr*e x z := (hP x z).trans (mul_le_mul_of_nonneg_left hes hLr)
    by_cases hsR : torusSteps (jSite x) (jSite z) ≤ R
    · rcases near_of_steps hR hsR with sh|fc
      · have : |((lay x:ℝ)/n)-((lay z:ℝ)/n)| ≤ R/n := by
          rw [← sub_div,abs_div,Nat.abs_cast]
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          have : |((lay x:ℤ):ℝ)-((lay z:ℤ):ℝ)| ≤ R := by
            rw [← Int.cast_sub,← Int.cast_abs,abs_sub_comm]; exact_mod_cast sh
          simpa using this
        have h1 := (hgL _ (lay_div_mem x) _ (lay_div_mem z)).trans (mul_le_mul_of_nonneg_left this hL)
        have h2 : |g ((lay x:ℝ)/n)-g ((lay z:ℝ)/n)| ≤ a+2*G*(F x*F z) := by
          have : L*(R/n)=L*R/n := by ring
          nlinarith
        calc _ ≤ (a+2*G*(F x*F z))*(Lr*e x z) :=
              mul_le_mul h2 hP' (abs_nonneg _) (by nlinarith)
          _ = _ := by ring
      · have fx : F x=1 := by simp only [F,fInd]; rw [if_pos fc.1]
        have fz : F z=1 := by simp only [F,fInd]; rw [if_pos fc.2]
        have h2 : |g ((lay x:ℝ)/n)-g ((lay z:ℝ)/n)| ≤ a+2*G*(F x*F z) := by
          rw [fx,fz]; nlinarith
        calc _ ≤ (a+2*G*(F x*F z))*(Lr*e x z) :=
              mul_le_mul h2 hP' (abs_nonneg _) (by nlinarith)
          _ = _ := by ring
    · push Not at hsR
      have hsR' : (R:ℝ) ≤ s := by simp only [s]; exact_mod_cast hsR.le
      have hsplit : Real.exp (-t*s) ≤ e x z*Real.exp (-(t/2)*R) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc _ ≤ (2*G)*(Lr*(e x z*Real.exp (-(t/2)*R))) :=
            mul_le_mul hd2 ((hP x z).trans (mul_le_mul_of_nonneg_left hsplit hLr)) (abs_nonneg _) (by linarith)
        _ ≤ Lr*e x z*(a+2*G*(F x*F z)) := by
            have : 0 ≤ Lr*e x z := mul_nonneg hLr (e0 x z)
            have h3 : 2*G*Real.exp (-(t/2)*R) ≤ a+2*G*(F x*F z) := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left h3 this]
  have pt : ∀ x z,(abs (u x))*(abs (w z))*(Lr*e x z*(a+2*G*(F x*F z))) ≤
      Lr*((a*(1/2))*(e x z*u x^2)+(a*(1/2))*(e x z*w z^2)+G*(e x z*(F x*u x^2))+G*(e x z*(F z*w z^2))) := by
    intro x z
    have q1 : (abs (u x))*(abs (w z)) ≤ (1/2)*u x^2+(1/2)*w z^2 := by
      have := two_mul_le_add_sq (abs (u x)) (abs (w z)); rw [sq_abs,sq_abs] at this; linarith
    have q2 : (abs (u x))*(abs (w z))*(F x*F z) ≤ (1/2)*(F x*u x^2)+(1/2)*(F z*w z^2) := by
      have := two_mul_le_add_sq (F x*abs (u x)) (F z*abs (w z))
      have e1 : (F x*abs (u x))^2=F x*u x^2 := by rw [mul_pow,sq_abs,sq,fInd_sq]
      have e2 : (F z*abs (w z))^2=F z*w z^2 := by rw [mul_pow,sq_abs,sq,fInd_sq]
      rw [e1,e2] at this; nlinarith
    have ha : 0 ≤ a := by linarith
    have k1 := mul_le_mul_of_nonneg_left q1 (mul_nonneg (mul_nonneg hLr (e0 x z)) ha)
    have k2 := mul_le_mul_of_nonneg_left q2 (mul_nonneg (mul_nonneg hLr (e0 x z)) (by linarith : 0 ≤ 2*G))
    nlinarith
  have sl : ∀ f : J → ℝ,(∀ x,0 ≤ f x) → ∑ x,∑ z,e x z*f x ≤ Cs*∑ x,f x := by
    intro f hf
    rw [mul_sum]; refine sum_le_sum fun x _ => ?_
    rw [← sum_mul,mul_comm,mul_comm Cs]
    exact mul_le_mul_of_nonneg_left (sumJ_exp (jSite x) ht2) (hf x)
  have sr : ∀ f : J → ℝ,(∀ x,0 ≤ f x) → ∑ x,∑ z,e x z*f z ≤ Cs*∑ x,f x := by
    intro f hf
    rw [sum_comm,mul_sum]; refine sum_le_sum fun z _ => ?_
    rw [← sum_mul,mul_comm]
    have : ∑ x,e x z=∑ x,Real.exp (-(t/2)*torusSteps (jSite z) (jSite x)) :=
      sum_congr rfl fun x _ => by simp only [e,torusSteps_symm]
    rw [this,mul_comm Cs]
    exact mul_le_mul_of_nonneg_left (sumJ_exp (jSite z) ht2) (hf z)
  have u2 : ∀ x,0 ≤ u x^2 := fun x => sq_nonneg _
  have w2 : ∀ x,0 ≤ w x^2 := fun x => sq_nonneg _
  have fu : ∀ x,0 ≤ F x*u x^2 := fun x => mul_nonneg (F0 x) (u2 x)
  have fw : ∀ x,0 ≤ F x*w x^2 := fun x => mul_nonneg (F0 x) (w2 x)
  have b1 := sl _ u2; have b2 := sr _ w2; have b3 := sl _ fu; have b4 := sr _ fw
  have ha : 0 ≤ a*(1/2) := by positivity
  calc |bil (posJ g*P-P*posJ g) u w| ≤ ∑ x,∑ z,(abs (u x))*(abs (w z))*|(posJ g*P-P*posJ g : Matrix J J ℝ) x z| := by
        unfold bil
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun z _ => le_of_eq ?_))
        rw [abs_mul,abs_mul]; ring
    _ ≤ ∑ x,∑ z,Lr*((a*(1/2))*(e x z*u x^2)+(a*(1/2))*(e x z*w z^2)+G*(e x z*(F x*u x^2))+G*(e x z*(F z*w z^2))) :=
        sum_le_sum fun x _ => sum_le_sum fun z _ =>
          (mul_le_mul_of_nonneg_left (entry x z) (by positivity)).trans (pt x z)
    _ = Lr*((a*(1/2))*∑ x,∑ z,e x z*u x^2+(a*(1/2))*∑ x,∑ z,e x z*w z^2+
          G*∑ x,∑ z,e x z*(F x*u x^2)+G*∑ x,∑ z,e x z*(F z*w z^2)) := by
        simp only [mul_sum,← sum_add_distrib]
    _ ≤ Lr*((a*(1/2))*(Cs*∑ x,u x^2)+(a*(1/2))*(Cs*∑ x,w x^2)+G*(Cs*∑ x,F x*u x^2)+G*(Cs*∑ x,F x*w x^2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hLr
        gcongr
    _ = _ := by
        rw [faceBand_eq,faceBand_eq]; ring

end SlabHeat3D
