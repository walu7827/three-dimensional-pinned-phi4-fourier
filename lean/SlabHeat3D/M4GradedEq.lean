import SlabHeat3D.M4GradeBridge
import SlabHeat3D.GibbsRise
import SlabHeat3D.ReversedGenerator
import SlabHeat3D.SliceProjection
import SlabHeat3D.DiagonalDriftSecondLine

/-!
# M4: the three pairings of the graded equation in le:gr-weak

growing.tex, le:gr-weak: "In degree `i` of `W`, Lemma le:graded and
`‖Π_iL^*x‖≤1/n` give `𝖡_ix_i=-ε𝖱_{i-2}x_{i-2}+F_i`". Paired with a test grade
`O_iH`, the true generator acting on the three neighbouring grades gives:

* from degree `i-2`, only the rise: `⟨O_iH,LO_{i-2}K⟩=ε⟨O_iH,O_i𝖱K⟩`
  (`rise_pair`; le:graded: "The top component is exactly `ε𝖱_j`");
* from degree `i`, the diagonal output `Q` (field `projection` of
  `DiagonalGradeEstimate`).
-/

namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate InnerProductSpace

variable {n M k i : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "L" => equilibriumAction ν g ε

include hν hg he in
/-- **The rise pairing.** Against a grade of degree `j+2`, the generator acting
on a grade of degree `j` reads only its exact top component `εu`. -/
theorem rise_pair {B A : Matrix I I ℝ} (inv : A*B=1) {K : symmetricTensors J (k+1)} {f u w : Ph → ℂ}
    {H : (Fin (k+2+1) → J) → ℂ}
    (hf : IsGibbsGrade B γ K.val f) (hu : IsGibbsGrade B γ (raisedTensor A K).val u)
    (hw : IsGibbsGrade B γ H w) :
    (∫ x,conj (w x)*L f x ∂γ)=(ε:ℂ)*∫ x,conj (w x)*u x ∂γ := by
  have r := grade_rise_remainder hν hg he A inv hf hu
  have m : L f-(ε:ℂ) • u ∈ phasePolys n M (k+2) := phase_polys_mono (by omega) (parts_phase r)
  obtain ⟨-,z⟩ := hw.2 m
  have tw := grade_growth hw
  have tf := action_growth (grade_growth hf) ν g ε
  have tu := grade_growth hu
  have i1 := tempered_pair_integrable hν hg he tw tf
  have i2 := tempered_pair_integrable hν hg he tw tu
  have z' : (∫ x,conj (w x)*(L f x-(ε:ℂ)*u x) ∂γ)=0 := by
    have e : (fun x => conj (w x)*(L f x-(ε:ℂ)*u x))=
        fun x => conj (conj ((L f-(ε:ℂ) • u) x)*w x) := by
      funext x; simp [mul_comm]
    rw [e,integral_conj,z,map_zero]
  have e2 : (fun x => conj (w x)*(L f x-(ε:ℂ)*u x))=
      fun x => conj (w x)*L f x-(ε:ℂ)*(conj (w x)*u x) := by
    funext x; ring
  rw [e2,integral_sub i1 (i2.const_mul _),integral_const_mul,sub_eq_zero] at z'
  exact z'

local notation "v" => realTrial hν hg he
local notation "Pol" => ParityPolynomial (Phase n M)

theorem generator_zero (ν g ε : ℝ) (x : Ph) : generator ν g ε 0 (fun _ => (0:ℝ)) x=0 := by
  have h := congrFun (action_diff (n:=n) (M:=M) (a:=0) (b:=0) (Function.HasTemperateGrowth.const 0)
    (Function.HasTemperateGrowth.const 0) ν g ε) x
  rw [sub_self,Pi.sub_apply,sub_self] at h
  have r := congrArg Complex.re h
  simpa [equilibriumAction,Function.comp_def] using r

theorem action_ofReal (ν g ε : ℝ) (f : Ph → ℝ) (x : Ph) :
    equilibriumAction ν g ε (fun x => (f x:ℂ)) x=(generator ν g ε 0 f x:ℂ) := by
  simp only [equilibriumAction,Function.comp_def,Complex.ofReal_re,Complex.ofReal_im,generator_zero]
  simp

theorem raised_cSlots (A : Matrix I I ℝ) {d : ℕ} (a : SlotArray J (d+1)) :
    complexRaise A (cSlots a)=cSlots (slotRaise A a) := by
  funext t
  have h0 : (Complex.im ∘ cSlots a)=0 := by funext t; simp [cSlots]
  have h1 : (Complex.re ∘ cSlots a)=a := by funext t; simp [cSlots]
  have z : slotRaise A (0 : SlotArray J (d+1)) t=0 := by
    simp [slotRaise,slotSym,slotInsert,slotCubic]
  simp only [complexRaise,h0,h1,z,cSlots]; simp

include hν hg he in
/-- **The rise pairing on real slot arrays.** -/
theorem real_rise_pair {U A : Matrix I I ℝ} (inv : A*U=1) {i : ℕ} (h : SlotArray J (2*(i+1)+2))
    {y : SlotArray J (2*i+2)} (hy : SlotSymmetric y) {f : Ph → ℝ} (hf : Pol (2*i+2) f)
    (e : v hf.temperate=(slotObservable hν hg he (d:=2*i) U y).val) :
    ⟪(slotObservable hν hg he (d:=2*(i+1)) U h).val,
        v (physical_trial_generator_temperate ν g ε 0 hf.temperate)⟫_ℝ=
      ε*⟪(slotObservable hν hg he (d:=2*(i+1)) U h).val,
        (slotObservable hν hg he (d:=2*(i+1)) U (slotRaise A y)).val⟫_ℝ := by
  obtain ⟨fh,hfh,eh,gh⟩ := slot_complex_grade hν hg he U h
  obtain ⟨fl,hfl,el,gl⟩ := slot_complex_grade hν hg he U y
  obtain ⟨fr,hfr,er,gr⟩ := slot_complex_grade hν hg he (i:=i+1) U (slotRaise A y)
  have ff : f=fl := real_trial_faithful hν hg he hf.temperate hfl.temperate (e.trans el.symm)
  subst ff
  let K : symmetricTensors J (2*i+1+1) := ⟨cSlots y,fun p t => by simp only [cSlots,hy p t]⟩
  have gu : IsGibbsGrade U γ (raisedTensor A K).val (fun x => (fr x:ℂ)) := by
    have : (raisedTensor A K).val=cSlots (slotRaise A y) := raised_cSlots A y
    rw [this]; exact gr
  have rp := rise_pair hν hg he inv (K:=K) gl gu gh
  simp only [action_ofReal] at rp
  have c : ∀ a b : Ph → ℝ,(fun x => conj ((a x:ℂ))*(b x:ℂ))=fun x => ((a x*b x:ℝ):ℂ) := by
    intro a b; funext x; simp
  rw [c,c,integral_complex_ofReal,integral_complex_ofReal] at rp
  have rp' : (∫ x,fh x*generator ν g ε 0 f x ∂γ)=ε*∫ x,fh x*fr x ∂γ := by exact_mod_cast rp
  rw [← eh,← er,real_trial_inner,real_trial_inner,rp']

/-- A real symmetric slot array as a complex symmetric tensor. -/
def symC {d : ℕ} (a : SlotArray J (d+1)) (ha : SlotSymmetric a) : symmetricTensors J (d+1) :=
  ⟨cSlots a,fun p t => by simp only [cSlots,ha p t]⟩

include hν hg he in
theorem grade_of_estimate {r : ℝ} {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U ν g ε r O E Q)
    {a : SlotArray J (2*i+2)} (ha : SlotSymmetric a) {f : Ph → ℝ} (hf : Pol (2*i+2) f)
    (e : v hf.temperate=(slotObservable hν hg he (d:=2*i) U a).val) :
    O (symC a ha)=fun x => (f x:ℂ) := by
  obtain ⟨fa,hfa,ea,ga⟩ := slot_complex_grade hν hg he U a
  have ff : f=fa := real_trial_faithful hν hg he hf.temperate hfa.temperate (e.trans ea.symm)
  subst ff
  exact gibbs_grade_unique hν hg he (hD.grade _) ga

include hν hg he in
/-- **The Gram pairing on real slot arrays** (field `gram` of le:graded). -/
theorem real_gram_pair {r : ℝ} {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U ν g ε r O E Q)
    {a b : SlotArray J (2*i+2)} (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    ⟪(slotObservable hν hg he (d:=2*i) U a).val,(slotObservable hν hg he (d:=2*i) U b).val⟫_ℝ=
      ((2*i+2).factorial:ℝ)*∑ t,a t*((E (symC b hb)).val t).re := by
  obtain ⟨fa,hfa,ea,-⟩ := slot_complex_grade hν hg he U a
  obtain ⟨fb,hfb,eb,-⟩ := slot_complex_grade hν hg he U b
  have oa := grade_of_estimate hν hg he hD ha hfa ea
  have ob := grade_of_estimate hν hg he hD hb hfb eb
  obtain ⟨-,gp⟩ := hD.gram (symC a ha) (symC b hb)
  rw [oa,ob] at gp
  have c : (fun x => conj ((fa x:ℂ))*(fb x:ℂ))=fun x => ((fa x*fb x:ℝ):ℂ) := by funext x; simp
  rw [c,integral_complex_ofReal] at gp
  have r := congrArg Complex.re gp
  rw [Complex.ofReal_re] at r
  rw [← ea,← eb,real_trial_inner,r]
  simp only [symC,cSlots,Complex.conj_ofReal]
  rw [show ((2*i+1+1).factorial:ℂ)=(((2*i+2).factorial:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,
    Complex.re_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.re_ofReal_mul]

include hν hg he in
/-- **The diagonal pairing on real slot arrays** (field `projection` of le:graded). -/
theorem real_diag_pair {r : ℝ} {O : symmetricTensors J (2*i+1+1) →ₗ[ℂ] (Ph → ℂ)} {E Q}
    {U : Matrix I I ℝ} (hD : DiagonalGradeEstimate U ν g ε r O E Q)
    {a b : SlotArray J (2*i+2)} (ha : SlotSymmetric a) (hb : SlotSymmetric b)
    {f : Ph → ℝ} (hf : Pol (2*i+2) f) (e : v hf.temperate=(slotObservable hν hg he (d:=2*i) U b).val) :
    ⟪(slotObservable hν hg he (d:=2*i) U a).val,v (physical_trial_generator_temperate ν g ε 0 hf.temperate)⟫_ℝ=
      ((2*i+2).factorial:ℝ)*∑ t,a t*((E (Q (symC b hb))).val t).re := by
  obtain ⟨fa,hfa,ea,-⟩ := slot_complex_grade hν hg he U a
  have oa := grade_of_estimate hν hg he hD ha hfa ea
  have ob := grade_of_estimate hν hg he hD hb hf e
  obtain ⟨-,-,dp⟩ := (hD.projection (symC b hb) _).mpr rfl (symC a ha)
  obtain ⟨-,gp⟩ := hD.gram (symC a ha) (Q (symC b hb))
  rw [gp,oa,ob] at dp
  simp only [action_ofReal] at dp
  have c : (fun x => conj ((fa x:ℂ))*(generator ν g ε 0 f x:ℂ))=
      fun x => ((fa x*generator ν g ε 0 f x:ℝ):ℂ) := by funext x; simp
  rw [c,integral_complex_ofReal] at dp
  have r := congrArg Complex.re dp
  rw [Complex.ofReal_re] at r
  rw [← ea,real_trial_inner,r]
  simp only [symC,cSlots,Complex.conj_ofReal]
  rw [show ((2*i+1+1).factorial:ℂ)=(((2*i+2).factorial:ℝ):ℂ) by push_cast; rfl,Complex.re_ofReal_mul,
    Complex.re_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [Complex.re_ofReal_mul]

end

end SlabHeat3D
