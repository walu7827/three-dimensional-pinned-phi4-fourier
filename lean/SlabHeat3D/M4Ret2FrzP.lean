import SlabHeat3D.M4Ret2FrzK

/-!
# M4, le:dir-return second line: the kernels of the symbol have finite range in all three directions

directional.tex, eq:dir-symbol: the kernels realizing the trigonometric wave-number factors are finite
sums of point kernels at fixed lattice vectors (`evenK`, `oddK`), so they have finite range in the
normal and the transverse directions (`evenK_kloc`, `oddK_kloc`); `trig_kernels_loc` is
`trig_kernels` with this locality added, as `frozen_far` requires.
-/

namespace SlabHeat3D
open Finset EulerSum
noncomputable section

theorem int_vm {M : ℕ} [NeZero M] (z : ℤ) : ((z : ZMod M)).valMinAbs.natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two M _ z (by rw [ZMod.coe_valMinAbs]) (ZMod.natAbs_valMinAbs_le _)

/-- The range of a plane-wave expansion in all three directions. -/
def pwR3 {κ : Type*} (F : Finset κ) (h : κ → ℤ × ℤ × ℤ) : ℕ :=
  F.sup fun i => max (h i).1.natAbs (max (h i).2.1.natAbs (h i).2.2.natAbs)

theorem pwR_le3 {κ : Type*} (F : Finset κ) (h : κ → ℤ × ℤ × ℤ) : pwR F h ≤ pwR3 F h :=
  Finset.sup_mono_fun fun i _ => le_max_left _ _

theorem pwR3_le {κ : Type*} {F : Finset κ} {h : κ → ℤ × ℤ × ℤ} {i : κ} (hi : i ∈ F) :
    (h i).1.natAbs ≤ pwR3 F h ∧ (h i).2.1.natAbs ≤ pwR3 F h ∧ (h i).2.2.natAbs ≤ pwR3 F h := by
  have := Finset.le_sup (f := fun i => max (h i).1.natAbs (max (h i).2.1.natAbs (h i).2.2.natAbs)) hi
  simp only at this
  refine ⟨(le_max_left _ _).trans this,?_,?_⟩
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans this
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans this

theorem kloc_mono {M : ℕ} {R R' : ℕ} {A A' : ℝ} {f : ℤ → Face M → ℝ} (hf : KLoc R A f) (hA : A ≤ A') (hR : R ≤ R') :
    KLoc R' A' f := by
  refine ⟨fun d y hd => hf.1 d y (lt_of_le_of_lt (by exact_mod_cast hR) hd),fun d y => (hf.2.1 d y).trans hA,
    fun d y h => ?_⟩
  obtain ⟨h1,h2⟩ := hf.2.2 d y h; exact ⟨h1.trans hR,h2.trans hR⟩

theorem ptK_kloc {M : ℕ} [NeZero M] {h : ℤ × ℤ × ℤ} {R : ℕ} (h1 : h.1.natAbs ≤ R) (h2 : h.2.1.natAbs ≤ R)
    (h3 : h.2.2.natAbs ≤ R) : KLoc R 1 (ptK (M:=M) h) := by
  refine ⟨ptK_range (by rw [Int.abs_eq_natAbs]; exact_mod_cast h1),fun d y => ?_,fun d y hne => ?_⟩
  · simp only [ptK]; split_ifs <;> norm_num
  · simp only [ptK] at hne
    split_ifs at hne with hc
    · obtain ⟨-,rfl⟩ := hc
      exact ⟨(int_vm _).trans h2,(int_vm _).trans h3⟩
    · exact absurd rfl hne

theorem kloc_sum {M : ℕ} {κ : Type*} (F : Finset κ) (a : κ → ℝ) (g : κ → ℤ → Face M → ℝ) {R : ℕ} {B : ℝ}
    (hg : ∀ i ∈ F,KLoc R B (g i)) (hB : 0 ≤ B) : KLoc R ((∑ i ∈ F,|a i|)*B) (fun d y => ∑ i ∈ F,a i*g i d y) := by
  refine ⟨fun d y hd => sum_eq_zero fun i hi => by rw [(hg i hi).1 d y hd,mul_zero],fun d y => ?_,fun d y hne => ?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hg i hi).2.1 d y) (abs_nonneg _)
  · obtain ⟨i,hi,hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hg i hi).2.2 d y (right_ne_zero_of_mul hne')

theorem kloc_add {M : ℕ} {f g : ℤ → Face M → ℝ} {R : ℕ} {A B : ℝ} (hf : KLoc R A f) (hg : KLoc R B g) :
    KLoc R (A+B) (fun d y => f d y+g d y) := by
  refine ⟨fun d y hd => by simp only [hf.1 d y hd,hg.1 d y hd,add_zero],fun d y => (abs_add_le _ _).trans
    (add_le_add (hf.2.1 d y) (hg.2.1 d y)),fun d y hne => ?_⟩
  beta_reduce at hne
  by_cases h : f d y=0
  · rw [h,zero_add] at hne; exact hg.2.2 d y hne
  · exact hf.2.2 d y h

theorem kloc_sub {M : ℕ} {f g : ℤ → Face M → ℝ} {R : ℕ} {A B : ℝ} (hf : KLoc R A f) (hg : KLoc R B g) :
    KLoc R (A+B) (fun d y => f d y-g d y) := by
  refine ⟨fun d y hd => by simp only [hf.1 d y hd,hg.1 d y hd,sub_zero],fun d y => (abs_sub _ _).trans
    (add_le_add (hf.2.1 d y) (hg.2.1 d y)),fun d y hne => ?_⟩
  beta_reduce at hne
  by_cases h : f d y=0
  · rw [h,zero_sub,neg_ne_zero] at hne; exact hg.2.2 d y hne
  · exact hf.2.2 d y h

theorem pm_kloc {M : ℕ} [NeZero M] {κ : Type*} {F : Finset κ} (h : κ → ℤ × ℤ × ℤ) :
    ∀ i ∈ F,KLoc (pwR3 F h) 1 (ptK (M:=M) (h i)) ∧ KLoc (pwR3 F h) 1 (ptK (M:=M) (-h i)) := fun i hi => by
  obtain ⟨a,b,c⟩ := pwR3_le (h:=h) hi
  exact ⟨ptK_kloc a b c,ptK_kloc (by simpa using a) (by simpa using b) (by simpa using c)⟩

theorem evenK_kloc {M : ℕ} [NeZero M] {κ : Type*} (F : Finset κ) (c : κ → ℂ) (h : κ → ℤ × ℤ × ℤ) :
    KLoc (pwR3 F h) (∑ i ∈ F,‖c i‖) (evenK (M:=M) F c h) := by
  have k := kloc_sum F (fun i => (c i).re/2) (fun i d y => ptK (M:=M) (h i) d y+ptK (-h i) d y)
    (fun i hi => kloc_add (pm_kloc h i hi).1 (pm_kloc h i hi).2) (by norm_num)
  refine kloc_mono k ?_ le_rfl
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    have := Complex.abs_re_le_norm (c i)
    rw [abs_div,abs_two]; linarith

theorem oddK_kloc {M : ℕ} [NeZero M] {κ : Type*} (F : Finset κ) (c : κ → ℂ) (h : κ → ℤ × ℤ × ℤ) :
    KLoc (pwR3 F h) (∑ i ∈ F,‖c i‖) (oddK (M:=M) F c h) := by
  have k := kloc_sum F (fun i => (c i).im/2) (fun i d y => ptK (M:=M) (h i) d y-ptK (-h i) d y)
    (fun i hi => kloc_sub (pm_kloc h i hi).1 (pm_kloc h i hi).2) (by norm_num)
  refine kloc_mono k ?_ le_rfl
  rw [sum_mul]
  exact sum_le_sum fun i _ => by
    have := Complex.abs_im_le_norm (c i)
    rw [abs_div,abs_two]; linarith

variable {ι : Type} [DecidableEq ι]

theorem trig_kernels_loc (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k) :
    ∃ A BT : ℝ,∃ R : ℕ,0 ≤ BT ∧
    (∀ i k,|(if i ∈ S then TE i k else 0)| ≤ BT ∧ |(if i ∈ S then TO i k else 0)| ≤ BT) ∧
    ∀ (M : ℕ) [NeZero M],∃ fE fO : ι → ℤ → Face M → ℝ,
      (∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i) ∧ (∀ p x,fE i (-p) (-x)=fE i p x) ∧ ∀ p x,fO i (-p) (-x)=-fO i p x) ∧
      (∀ i,KLoc R A (fE i) ∧ KLoc R A (fO i)) ∧
      ∀ n,2*R ≤ n → (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=(if i ∈ S then TE i (gwv k) else 0)) ∧
        ∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*(if i ∈ S then TO i (gwv k) else 0) := by
  classical
  have pE : ∀ i,PWSum (fun k => if i ∈ S then TE i k else 0) := fun i => by
    by_cases hi : i ∈ S
    · simp only [hi,if_true]; exact trigAlg_pwsum (hT i hi).1
    · simp only [hi,if_false]; exact pwsum_const 0
  have pO : ∀ i,PWSum (fun k => if i ∈ S then TO i k else 0) := fun i => by
    by_cases hi : i ∈ S
    · simp only [hi,if_true]; exact trigAlg_pwsum (hT i hi).2.1
    · simp only [hi,if_false]; exact pwsum_const 0
  choose κE FE cE hE eE using pE
  choose κO FO cO hO eO using pO
  set GE : ∀ i,Finset (κE i) := fun i => if i ∈ S then FE i else ∅
  set GO : ∀ i,Finset (κO i) := fun i => if i ∈ S then FO i else ∅
  have eE' : ∀ i k,((if i ∈ S then TE i k else 0 : ℝ):ℂ)=∑ q ∈ GE i,cE i q*pw (hE i q) k := fun i k => by
    by_cases hi : i ∈ S
    · simp only [GE,hi,if_true]; have := eE i k; simp only [hi,if_true] at this; exact this
    · simp [GE,hi]
  have eO' : ∀ i k,((if i ∈ S then TO i k else 0 : ℝ):ℂ)=∑ q ∈ GO i,cO i q*pw (hO i q) k := fun i k => by
    by_cases hi : i ∈ S
    · simp only [GO,hi,if_true]; have := eO i k; simp only [hi,if_true] at this; exact this
    · simp [GO,hi]
  set A := ∑ i ∈ S,((∑ q ∈ FE i,‖cE i q‖)+∑ q ∈ FO i,‖cO i q‖)
  set R := S.sup fun i => max (pwR3 (FE i) (hE i)) (pwR3 (FO i) (hO i))
  set BT := ∑ i ∈ S,(‖TE i‖+‖TO i‖)
  have hBT : 0 ≤ BT := sum_nonneg fun i _ => by positivity
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => by positivity
  have hAE : ∀ i,∑ q ∈ GE i,‖cE i q‖ ≤ A ∧ ∑ q ∈ GO i,‖cO i q‖ ≤ A := fun i => by
    by_cases hi : i ∈ S
    · simp only [GE,GO,hi,if_true]
      have := single_le_sum (f:=fun i => ((∑ q ∈ FE i,‖cE i q‖)+∑ q ∈ FO i,‖cO i q‖)) (fun j _ => by positivity) hi
      have : 0 ≤ ∑ q ∈ FO i,‖cO i q‖ := sum_nonneg fun _ _ => norm_nonneg _
      have : 0 ≤ ∑ q ∈ FE i,‖cE i q‖ := sum_nonneg fun _ _ => norm_nonneg _
      constructor <;> linarith
    · simp only [GE,GO,hi,if_false,sum_empty]; exact ⟨hA0,hA0⟩
  have hRE3 : ∀ i,pwR3 (GE i) (hE i) ≤ R ∧ pwR3 (GO i) (hO i) ≤ R := fun i => by
    by_cases hi : i ∈ S
    · simp only [GE,GO,hi,if_true]
      have := le_sup (f:=fun i => max (pwR3 (FE i) (hE i)) (pwR3 (FO i) (hO i))) hi
      exact ⟨(le_max_left _ _).trans this,(le_max_right _ _).trans this⟩
    · simp [GE,GO,hi,pwR3]
  have hRE : ∀ i,pwR (GE i) (hE i) ≤ R ∧ pwR (GO i) (hO i) ≤ R := fun i =>
    ⟨(pwR_le3 _ _).trans (hRE3 i).1,(pwR_le3 _ _).trans (hRE3 i).2⟩
  refine ⟨A,BT,R,hBT,fun i k => ?_,fun M _ => ⟨fun i => evenK (GE i) (cE i) (hE i),
    fun i => oddK (GO i) (cO i) (hO i),fun i => ⟨ptsum_mono (evenK_ptsum _ _ _) (hAE i).1 (hRE i).1,
      ptsum_mono (oddK_ptsum _ _ _) (hAE i).2 (hRE i).2,evenK_sym _ _ _,oddK_sym _ _ _⟩,
    fun i => ⟨kloc_mono (evenK_kloc _ _ _) (hAE i).1 (hRE3 i).1,kloc_mono (oddK_kloc _ _ _) (hAE i).2 (hRE3 i).2⟩,
    fun n hn => ⟨fun i k => ?_,fun i k => ?_⟩⟩⟩
  · by_cases hi : i ∈ S
    · simp only [hi,if_true]
      have s := single_le_sum (f:=fun i => ‖TE i‖+‖TO i‖) (fun j _ => by positivity) hi
      have a1 := (TE i).norm_coe_le_norm k
      have a2 := (TO i).norm_coe_le_norm k
      rw [Real.norm_eq_abs] at a1 a2
      constructor <;> linarith [norm_nonneg (TE i),norm_nonneg (TO i)]
    · simp only [hi,if_false,abs_zero]; exact ⟨hBT,hBT⟩
  · exact perHat_evenK (eE' i) (fun k => by
      by_cases hi : i ∈ S
      · simp only [hi,if_true]; exact (hT i hi).2.2.1 k
      · simp [hi]) (by have := (hRE i).1; omega) k
  · exact perHat_oddK (eO' i) (fun k => by
      by_cases hi : i ∈ S
      · simp only [hi,if_true]; exact (hT i hi).2.2.2 k
      · simp [hi]) (by have := (hRE i).2; omega) k

end
end SlabHeat3D
