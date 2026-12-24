import SlabHeat3D.M4RetPj
import SlabHeat3D.M4SymbolFourier

/-!
# M4: the kernels of a symbol

directional.tex, eq:dir-symbol and eq:dir-S: the trigonometric wave-number factors `T_E` (even) and `T_O`
(odd) of a symbol are realized by finite-range face kernels whose periodic transforms are exactly `T_E`
and `-iT_O` once `n≥2R` (`trig_kernels`); the factors are bounded and the kernels are reflection
symmetric, as le:dir-transport requires.
-/

namespace SlabHeat3D
open Finset EulerSum

variable {ι : Type} [DecidableEq ι]

theorem ptsum_mono {M : ℕ} {A A' : ℝ} {R R' : ℕ} {f : ℤ → Face M → ℝ} (hf : PtSum A R f) (hA : A ≤ A')
    (hR : R ≤ R') : PtSum A' R' f := by
  obtain ⟨κ,F,a,h,e,s,r⟩ := hf
  exact ⟨κ,F,a,h,e,s.trans hA,fun i hi => (r i hi).trans (by exact_mod_cast hR)⟩

/-- **The kernels of the wave-number factors of a symbol.** -/
theorem trig_kernels (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k) :
    ∃ A BT : ℝ,∃ R : ℕ,0 ≤ BT ∧
    (∀ i k,|(if i ∈ S then TE i k else 0)| ≤ BT ∧ |(if i ∈ S then TO i k else 0)| ≤ BT) ∧
    ∀ (M : ℕ) [NeZero M],∃ fE fO : ι → ℤ → Face M → ℝ,
      (∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i) ∧ (∀ p x,fE i (-p) (-x)=fE i p x) ∧ ∀ p x,fO i (-p) (-x)=-fO i p x) ∧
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
  set R := S.sup fun i => max (pwR (FE i) (hE i)) (pwR (FO i) (hO i))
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
  have hRE : ∀ i,pwR (GE i) (hE i) ≤ R ∧ pwR (GO i) (hO i) ≤ R := fun i => by
    by_cases hi : i ∈ S
    · simp only [GE,GO,hi,if_true]
      have := le_sup (f:=fun i => max (pwR (FE i) (hE i)) (pwR (FO i) (hO i))) hi
      exact ⟨(le_max_left _ _).trans this,(le_max_right _ _).trans this⟩
    · simp [GE,GO,hi,pwR]
  refine ⟨A,BT,R,hBT,fun i k => ?_,fun M _ => ⟨fun i => evenK (GE i) (cE i) (hE i),
    fun i => oddK (GO i) (cO i) (hO i),fun i => ⟨ptsum_mono (evenK_ptsum _ _ _) (hAE i).1 (hRE i).1,
      ptsum_mono (oddK_ptsum _ _ _) (hAE i).2 (hRE i).2,evenK_sym _ _ _,oddK_sym _ _ _⟩,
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

end SlabHeat3D
