import SlabHeat3D.M4Ret2FrzF

/-!
# M4, le:dir-return second line: the kernels of the frozen pieces are local, and face-local against
their periodic wraps

directional.tex, the realization of the weight: the kernels `f` have finite range in all three directions
(`KLoc`). Then the midpoint kernel `\mathrm{midK}_1f` and its periodic wrap are torus-local
(`midK_tloc`, `perK_tloc`), and their difference lives on corner pairs at the faces (`midper_corner`),
so it is face-local (`kern_floc`). With `roots_floc` and `realMat_far`/`realMat_cut` this gives the far
conditions of the frozen pieces against the periodic pieces (`frozen_far`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "FI" => farM (faceDepth (n:=n) (M:=M))

/-- A kernel of finite range in all three directions, with bounded entries. -/
def KLoc (R : ℕ) (A : ℝ) (f : ℤ → Face M → ℝ) : Prop :=
  NRange R f ∧ (∀ d y,|f d y| ≤ A) ∧ ∀ d y,f d y ≠ 0 → y.1.valMinAbs.natAbs ≤ R ∧ y.2.valMinAbs.natAbs ≤ R

theorem crep_vm (d : Fin (n+1)) : (zN d).valMinAbs.natAbs ≤ (crep d).natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min,zN_val']
  have := d.isLt
  unfold crep
  split_ifs with h <;> omega

theorem kloc_entry {R : ℕ} {A μ : ℝ} (hμ : 0 ≤ μ) {f : ℤ → Face M → ℝ} (hf : KLoc R A f) {d : ℤ} {y : Face M}
    {t : ℝ} (ht : f d y ≠ 0 → t ≤ 3*R) : |f d y| ≤ A*Real.exp (3*μ*R)*Real.exp (-μ*t) := by
  by_cases h : f d y=0
  · rw [h,abs_zero]
    have := (abs_nonneg _).trans (hf.2.1 d y); positivity
  have hA := hf.2.1 d y
  have hA0 := (abs_nonneg _).trans hA
  refine hA.trans ?_
  rw [mul_assoc,← Real.exp_add]
  have : 0 ≤ 3*μ*R+-μ*t := by have := ht h; nlinarith
  have := Real.one_le_exp this
  nlinarith

theorem midK_tloc {R : ℕ} {A μ : ℝ} (hμ : 0 ≤ μ) {f : ℤ → Face M → ℝ} (hf : KLoc R A f) :
    TLoc id id (midK n (fun _ => 1) f) (A*Real.exp (3*μ*R)) μ := fun l l' => by
  simp only [midK,one_mul,id]
  refine kloc_entry hμ hf fun h => ?_
  obtain ⟨h2,h3⟩ := hf.2.2 _ _ h
  have h1 : |((l.1:ℕ):ℤ)-(l'.1:ℕ)| ≤ R := by
    by_contra hc; push Not at hc; exact h (hf.1 _ _ hc)
  rw [torusSteps_symm]
  unfold torusSteps tnorm
  have hv := layer_vm_le l'.1 l.1
  simp only [Prod.fst_sub,Prod.snd_sub] at h2 h3 ⊢
  have : (((l.1.val:ℤ)-l'.1.val).natAbs:ℤ) ≤ R := by rw [Int.natCast_natAbs]; exact h1
  push_cast
  have e1 : ((zN (l.1-l'.1)).valMinAbs.natAbs:ℝ) ≤ R := by exact_mod_cast (show (zN (l.1-l'.1)).valMinAbs.natAbs ≤ R by omega)
  have e2 : ((l.2.1-l'.2.1).valMinAbs.natAbs:ℝ) ≤ R := by exact_mod_cast h2
  have e3 : ((l.2.2-l'.2.2).valMinAbs.natAbs:ℝ) ≤ R := by exact_mod_cast h3
  linarith

theorem perK_tloc {R : ℕ} {A μ : ℝ} (hμ : 0 ≤ μ) {f : ℤ → Face M → ℝ} (hf : KLoc R A f) :
    TLoc id id (perK (n:=n) (wrapP f)) (A*Real.exp (3*μ*R)) μ := fun l l' => by
  simp only [perK,wrapP,id]
  refine kloc_entry hμ hf fun h => ?_
  obtain ⟨h2,h3⟩ := hf.2.2 _ _ h
  have h1 : |crep (l-l').1| ≤ R := by
    by_contra hc; push Not at hc; exact h (hf.1 _ _ hc)
  rw [torusSteps_symm]
  unfold torusSteps tnorm
  have hv := crep_vm (l-l').1
  have : ((crep (l-l').1).natAbs:ℤ) ≤ R := by rw [Int.natCast_natAbs]; exact h1
  have e1 : ((zN (l-l').1).valMinAbs.natAbs:ℝ) ≤ R := by exact_mod_cast (show (zN (l-l').1).valMinAbs.natAbs ≤ R by omega)
  have e2 : (((l-l').2.1).valMinAbs.natAbs:ℝ) ≤ R := by exact_mod_cast h2
  have e3 : (((l-l').2.2).valMinAbs.natAbs:ℝ) ≤ R := by exact_mod_cast h3
  push_cast
  linarith

theorem midper_corner {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (hR : 2*R<n+1) (l l' : I)
    (h : (midK n (fun _ => 1) f-perK (wrapP f) : Matrix I I ℝ) l l' ≠ 0) : faceDepth l ≤ R ∧ faceDepth l' ≤ R := by
  have hc : ¬(((l.1:ℕ):ℤ)-(l'.1:ℕ)<n+1-R ∧ ((l'.1:ℕ):ℤ)-(l.1:ℕ)<n+1-R) := fun hc =>
    h (by rw [sub_apply,mid_eq_per hf hR l l' hc,sub_self])
  have h1 := l.1.isLt; have h2 := l'.1.isLt
  unfold faceDepth
  omega

theorem kern_floc {R : ℕ} {A μ : ℝ} (hμ : 0 ≤ μ) {f : ℤ → Face M → ℝ} (hf : KLoc R A f) (hR : 2*R<n+1) :
    FLoc (midK n (fun _ => 1) f-perK (wrapP f)) ((A*Real.exp (3*μ*R)+A*Real.exp (3*μ*R))*Real.exp (2*μ*R)) μ := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf.2.1 0 0)
  exact floc_corner (by positivity) hμ (tloc_sub (midK_tloc hμ hf) (perK_tloc hμ hf))
    fun x y hxy => midper_corner hf.1 hR x y hxy

theorem kloc_zero (R : ℕ) {A : ℝ} (hA : 0 ≤ A) : KLoc (M:=M) R A (fun _ _ => 0) :=
  ⟨fun _ _ _ => rfl,fun _ _ => by simpa using hA,fun _ _ h => absurd rfl h⟩

theorem cFar_nonneg {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ) : 0 ≤ cFar Q μ := by
  have := cTri_nonneg hμ; have := nF_nonneg (show 0<μ/2 by positivity); unfold cFar; positivity

theorem cCut_nonneg {Q μ : ℝ} (hQ : 0 ≤ Q) (hμ : 0<μ) : 0 ≤ cCut Q μ := by
  have := nT_nonneg (show 0<μ/2 by positivity); have := nT_nonneg (show 0<μ/4 by positivity)
  unfold cCut; positivity

/-- **The far conditions of the frozen pieces** (proof of le:dir-return, second line): the realization
on the free root with midpoint kernels against the realization on the bare root with the periodic
kernels is small on the far columns, and the frozen realization has small far-from-near blocks,
uniformly in `n,M`. -/
theorem frozen_far {ν : ℝ} (hν : 0<ν) (R : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Qs cs : ℝ,0 ≤ Qs ∧ 0<cs ∧ ∀ (n M : ℕ) [NeZero M],2*R<n+1 → ∀ (fE fO : ℤ → Face M → ℝ),
      KLoc R A fE → KLoc R A fO →
      (∀ k : ℕ,‖(realMat (freeRoot n M hν) (midK n (fun _ => 1) fE) (midK n (fun _ => 1) fO)-
          realMat (bareRoot ν n M) (perK (wrapP fE)) (perK (wrapP fO)))*farP k‖ ≤ Qs*Real.exp (-cs*k)) ∧
      (∀ k' k : ℕ,‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP k')*
          realMat (freeRoot n M hν) (midK n (fun _ => 1) fE) (midK n (fun _ => 1) fO)*farP k‖ ≤
        Qs*Real.exp (-cs*((k:ℝ)-k'))) := by
  obtain ⟨Q0,μ,hQ0,hμ,hr⟩ := roots_floc hν
  set Kc := A*Real.exp (3*μ*R)
  set Kd := (A*Real.exp (3*μ*R)+A*Real.exp (3*μ*R))*Real.exp (2*μ*R)
  have hKc : 0 ≤ Kc := by positivity
  have hKd : 0 ≤ Kd := by positivity
  set Q := Q0+Kc+Kd
  have hQ : 0 ≤ Q := by positivity
  have hF0 := cFar_nonneg hQ hμ
  have hC0 := cCut_nonneg hQ hμ
  have nF8 := nF_nonneg (show 0<μ/8 by positivity)
  have nT8 := nT_nonneg (show 0<μ/8 by positivity)
  refine ⟨4*(cFar Q μ*nF (μ/8))+4*(cCut Q μ*nT (μ/8)),μ/8,by positivity,by positivity,?_⟩
  intro n M _ hR fE fO hE hO
  obtain ⟨tF,tW,dF⟩ := hr n M
  have up : ∀ {X : Matrix (Site n M) (Site n M) ℝ} {P : ℝ},TLoc id id X P μ → P ≤ Q → TLoc id id X Q μ :=
    fun h hP => tloc_mono h hQ hP le_rfl
  have upF : ∀ {X : Matrix (Site n M) (Site n M) ℝ} {P : ℝ},FLoc X P μ → P ≤ Q → FLoc X Q μ :=
    fun h hP => floc_mono h hQ hP le_rfl
  have l0 : Q0 ≤ Q := by linarith
  have lc : Kc ≤ Q := by linarith
  have ld : Kd ≤ Q := by linarith
  have mE := up (midK_tloc hμ.le hE) lc
  have mO := up (midK_tloc hμ.le hO) lc
  have pE := up (perK_tloc hμ.le hE) lc
  have pO := up (perK_tloc hμ.le hO) lc
  have kE := upF (kern_floc hμ.le hE hR) ld
  have kO := upF (kern_floc hμ.le hO hR) ld
  have e1 : ∀ x : ℝ,0 ≤ x → cFar Q μ*x*nF (μ/8) ≤ (4*(cFar Q μ*nF (μ/8))+4*(cCut Q μ*nT (μ/8)))*x/4 := by
    intro x hx; have : 0 ≤ cCut Q μ*nT (μ/8)*x := by positivity
    nlinarith
  refine ⟨fun k => ?_,fun k' k => ?_⟩
  · have h := realMat_far hQ hμ (up tF l0) (up tW l0) mE pE mO pO (upF dF l0) kE kO k
    have := e1 _ (Real.exp_pos (-(μ/8)*k)).le
    have e : Real.exp (-(μ/8)*k)=Real.exp (-(μ/8)*k) := rfl
    nlinarith
  · have h := realMat_cut hQ hμ (up tF l0) mE mO k' k
    have hx := (Real.exp_pos (-(μ/8)*((k:ℝ)-k'))).le
    have : 0 ≤ cFar Q μ*nF (μ/8)*Real.exp (-(μ/8)*((k:ℝ)-k')) := by positivity
    nlinarith

end
end SlabHeat3D
