import SlabHeat3D.M4P1Aux

/-!
# M4: precision (P1) on one leg

directional.tex, "Two levels of precision": "(P1) For a fixed finite family of continuous symbols, a
nonnegative scalar inequality may be used as a quadratic form on `Z_i` with an arbitrary prescribed
relative error `ζ‖Z_i‖^2` and an additive `η_*`: approximate each wave-number factor uniformly, freeze
`x` on normal blocks … with a smooth partition of unity, and use the Fourier transform for the
frozen diagonal symbol." Here for trigonometric wave-number factors: if `∑_ig_i(x)\Re σ_i(s,k)≥0` on
`[0,1]`, then `⟨y,[a]y⟩≥-ζ‖y‖^2-C\sum_{\text{depth}<R}|y|^2` for `n≥N`. The additive term is the face
band (the seam of the periodic sampling), which on the tensors is `η_*`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Fin.CommRing

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- **One frozen block**: if `g_i(x)` stays within `ε'` of `g_i(x_b)` on the support of `v` and the frozen
symbol is nonnegative, then `⟨v,[a]v⟩≥-(\sum_iS_i)ε'‖v‖^2`. -/
theorem block_bound {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (c : ι → κ → Bool → ℂ)
    (h : ι → κ → ℤ × ℤ × ℤ) {xb : ℝ}
    (hpos : ∀ (s : Bool) (k : SlabWave),0 ≤ ∑ i,g i xb*(∑ j,c i j s*pw (h i j) k).re)
    {S : ι → ℝ} (hS : ∀ i β,‖trigSym (n:=n) (M:=M) (c i) (h i) β‖ ≤ S i) {ε' : ℝ} (hε : 0 ≤ ε') (v : J → ℝ)
    (hv : ∀ i x,((g i ((lay x:ℝ)/n)-g i xb)*v x)^2 ≤ ε'^2*v x^2) :
    -(∑ i,S i)*ε'*∑ x,v x^2 ≤ bil (quantSym (n:=n) (M:=M) g c h) v v := by
  rw [quantSym_bil]
  set P := fun i => polMat (n:=n) (M:=M) (trigSym (c i) (h i))
  set d := fun i x => (g i ((lay x:ℝ)/n)-g i xb)*v x
  have split : ∀ i,(fun x => g i ((lay (n:=n) (M:=M) x:ℝ)/n)*v x)=fun x => g i xb*v x+d i x := fun i => by
    funext x; simp only [d]; ring
  simp only [split,bil_lin_left,bil_lin_right]
  have hv0 : 0 ≤ ∑ x,v x^2 := sum_nonneg fun x _ => sq_nonneg _
  have hd : ∀ i,∑ x,d i x^2 ≤ ε'^2*∑ x,v x^2 := fun i => by rw [mul_sum]; exact sum_le_sum fun x _ => hv i x
  have hS0 : ∀ i,0 ≤ S i := fun i => (norm_nonneg _).trans (hS i (Classical.arbitrary _))
  have e1 : ∀ i,|bil (P i) (d i) v| ≤ S i*ε'*∑ x,v x^2 := fun i => by
    have k := polMat_bil_sq (hS i) (d i) v
    have k2 : (bil (P i) (d i) v)^2 ≤ (S i*ε'*∑ x,v x^2)^2 := by
      refine k.trans ?_
      have := mul_le_mul_of_nonneg_left (hd i) (sq_nonneg (S i))
      calc S i^2*(∑ x,d i x^2)*(∑ x,v x^2) ≤ S i^2*(ε'^2*∑ x,v x^2)*(∑ x,v x^2) :=
            mul_le_mul_of_nonneg_right this hv0
        _=_ := by ring
    have := sq_le_sq.mp k2
    rwa [abs_of_nonneg (by have := hS0 i; positivity : 0 ≤ S i*ε'*∑ x,v x^2)] at this
  have e2 : ∀ i,|bil (P i) v (d i)| ≤ S i*ε'*∑ x,v x^2 := fun i => by
    have k := polMat_bil_sq (hS i) v (d i)
    have k2 : (bil (P i) v (d i))^2 ≤ (S i*ε'*∑ x,v x^2)^2 := by
      refine k.trans ?_
      have := mul_le_mul_of_nonneg_left (hd i) (mul_nonneg (sq_nonneg (S i)) hv0)
      calc S i^2*(∑ x,v x^2)*(∑ x,d i x^2) ≤ S i^2*(∑ x,v x^2)*(ε'^2*∑ x,v x^2) := this
        _=_ := by ring
    have := sq_le_sq.mp k2
    rwa [abs_of_nonneg (by have := hS0 i; positivity : 0 ≤ S i*ε'*∑ x,v x^2)] at this
  -- the frozen symbol
  have froz : 0 ≤ ∑ i,g i xb*bil (P i) v v := by
    rw [← polMat_bil_lin]
    refine polMat_bil_nonneg (fun β => ?_) v
    rw [Complex.re_sum]
    have := hpos β.2 (gwv β.1)
    refine this.trans_eq (sum_congr rfl fun i _ => ?_)
    rw [Complex.re_ofReal_mul]; rfl
  have expand : ∑ i,(1/2)*(g i xb*bil (P i) v v+bil (P i) (d i) v+(g i xb*bil (P i) v v+bil (P i) v (d i)))=
      ∑ i,g i xb*bil (P i) v v+∑ i,(1/2)*(bil (P i) (d i) v+bil (P i) v (d i)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [expand]
  have low : -(∑ i,S i)*ε'*∑ x,v x^2 ≤ ∑ i,(1/2)*(bil (P i) (d i) v+bil (P i) v (d i)) := by
    have : ∀ i,-(S i*ε'*∑ x,v x^2) ≤ (1/2)*(bil (P i) (d i) v+bil (P i) v (d i)) := fun i => by
      have a := neg_abs_le (bil (P i) (d i) v); have b := neg_abs_le (bil (P i) v (d i))
      linarith [e1 i,e2 i]
    calc -(∑ i,S i)*ε'*∑ x,v x^2=∑ i,-(S i*ε'*∑ x,v x^2) := by rw [sum_neg_distrib,neg_mul,neg_mul,sum_mul,sum_mul]
      _ ≤ _ := sum_le_sum fun i _ => this i
  linarith

theorem swap4 {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] (F : X → Y → A → B → ℝ) :
    ∑ x,∑ z,∑ i,∑ j,F x z i j=∑ i,∑ j,∑ x,∑ z,F x z i j := by
  calc ∑ x,∑ z,∑ i,∑ j,F x z i j=∑ x,∑ i,∑ z,∑ j,F x z i j := sum_congr rfl fun x _ => sum_comm
    _=∑ i,∑ x,∑ z,∑ j,F x z i j := sum_comm
    _=∑ i,∑ x,∑ j,∑ z,F x z i j := sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_comm
    _=∑ i,∑ j,∑ x,∑ z,F x z i j := sum_congr rfl fun i _ => sum_comm

/-- The block partition `χ_b(x)=χ_b(\text{layer}/L)`, `b<n+2`. -/
def chiB (L : ℕ) (b : Fin (n+2)) (x : J) : ℝ := pouChi b.val ((lay x:ℝ)/L)

theorem chiB_sum {L : ℕ} (hL : 1 ≤ L) (x : J) : ∑ b,chiB (n:=n) (M:=M) L b x^2=1 := by
  unfold chiB
  rw [Fin.sum_univ_eq_sum_range (fun b => pouChi b ((lay x:ℝ)/L)^2)]
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0:ℝ) ≤ (lay x:ℝ)/L := by positivity
  have h1 : (lay x:ℝ)/L ≤ n := by
    rw [div_le_iff₀ (by linarith)]
    have : (lay x:ℝ) ≤ n := by exact_mod_cast lay_le x
    nlinarith
  exact pouChi_sum h0 (by push_cast; linarith)

/-- The localization weight `W(x,z)=\frac12∑_b(χ_b(x)-χ_b(z))^2`. -/
def wB (L : ℕ) (x z : J) : ℝ := (1/2)*∑ b : Fin (n+2),(chiB (n:=n) (M:=M) L b x-chiB L b z)^2

theorem wB_nonneg (L : ℕ) (x z : J) : 0 ≤ wB (n:=n) (M:=M) L x z := by
  unfold wB; positivity

/-- **The weight on a short periodic step**: `W≤2π^2R^2/L^2`, or both ends are within `R` of a face and
`W≤2`. -/
theorem wB_step {L : ℕ} (hL : 1 ≤ L) {R : ℕ} (hR : 2*R<n+1) (x z : J) (k : ℤ) (hk : |k| ≤ R)
    (hc : (jSite z).1=(jSite x).1-(k:Fin (n+1))) :
    wB (n:=n) (M:=M) L x z ≤ 2*Real.pi^2*R^2/L^2+
      2*((if faceDepth (jSite x)<R then (1:ℝ) else 0)*(if faceDepth (jSite z)<R then (1:ℝ) else 0)) := by
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have e : wB (n:=n) (M:=M) L x z=(1/2)*∑ b ∈ Finset.range (n+2),(pouChi b ((lay x:ℝ)/L)-pouChi b ((lay z:ℝ)/L))^2 := by
    unfold wB chiB
    rw [Fin.sum_univ_eq_sum_range (fun b => (pouChi b ((lay x:ℝ)/L)-pouChi b ((lay z:ℝ)/L))^2)]
  obtain ⟨w1,w2⟩ := pou_weight ((lay x:ℝ)/L) ((lay z:ℝ)/L) (n+2)
  have p0 : 0 ≤ 2*Real.pi^2*R^2/L^2 := by positivity
  rcases fin_step_cases hR (jSite x).1 (jSite z).1 k hk hc with hs|⟨ha,hb⟩
  · have hd : ((lay x:ℝ)/L-(lay z:ℝ)/L)^2 ≤ (R:ℝ)^2/L^2 := by
      rw [← sub_div,div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : |(lay x:ℝ)-(lay z:ℝ)| ≤ R := by
        have h' : |((jSite z).1.val:ℤ)-(jSite x).1.val| ≤ R := hs
        rw [abs_sub_comm]
        have : ((lay z:ℝ)-(lay x:ℝ))=((((jSite z).1.val:ℤ)-(jSite x).1.val : ℤ):ℝ) := by
          unfold lay; push_cast; ring
        rw [this]; exact_mod_cast h'
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have nn : 0 ≤ (if faceDepth (jSite x)<R then (1:ℝ) else 0)*(if faceDepth (jSite z)<R then (1:ℝ) else 0) := by
      split_ifs <;> norm_num
    rw [e]
    calc _ ≤ 2*Real.pi^2*((lay x:ℝ)/L-(lay z:ℝ)/L)^2 := w1
      _ ≤ 2*Real.pi^2*((R:ℝ)^2/L^2) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ _ := by rw [mul_div_assoc]; linarith
  · have hfx : faceDepth (jSite x)<R := ha
    have hfz : faceDepth (jSite z)<R := hb
    rw [if_pos hfx,if_pos hfz,e]
    have s1 := chiB_sum (n:=n) (M:=M) hL x
    have s2 := chiB_sum (n:=n) (M:=M) hL z
    unfold chiB at s1 s2
    rw [Fin.sum_univ_eq_sum_range (fun b => pouChi b ((lay x:ℝ)/L)^2)] at s1
    rw [Fin.sum_univ_eq_sum_range (fun b => pouChi b ((lay z:ℝ)/L)^2)] at s2
    rw [s1,s2] at w2
    linarith

/-- **The localization error**: `|∑_{x,z}y_x[a]_{xz}y_zW(x,z)|≤K(4π^2R^2L^{-2}‖y‖^2+4\sum_{\text{depth}<R}y^2)`. -/
theorem err_bound {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (c : ι → κ → Bool → ℂ)
    (h : ι → κ → ℤ × ℤ × ℤ) {L : ℕ} (hL : 1 ≤ L) {R : ℕ} (hR : 2*R<n+1) (hRh : ∀ i j,|(h i j).1| ≤ R)
    {G : ι → ℝ} (hG : ∀ i (x : J),|g i ((lay x:ℝ)/n)| ≤ G i) (y : J → ℝ) :
    |∑ x,∑ z,y x*quantSym (n:=n) (M:=M) g c h x z*y z*wB L x z| ≤
      (∑ i,G i*∑ j,∑ s,‖c i j s‖)*(4*Real.pi^2*R^2/L^2*∑ x,y x^2+
        4*∑ x,(if faceDepth (jSite x)<R then y x^2 else 0)) := by
  set C := fun i j => ∑ s,‖c i j s‖
  set cond := fun i j (x z : J) => jSite z=jSite x-stepOf n M (h i j)
  set nx := fun x : J => if faceDepth (jSite x)<R then (1:ℝ) else 0
  set f := fun x => nx x*y x
  set a := 2*Real.pi^2*R^2/L^2
  have hG0 : ∀ i,0 ≤ G i := fun i => (abs_nonneg _).trans (hG i (Classical.arbitrary _))
  have hC0 : ∀ i j,0 ≤ C i j := fun i j => sum_nonneg fun s _ => norm_nonneg _
  have hnx : ∀ x,nx x=0 ∨ nx x=1 := fun x => by simp only [nx]; split_ifs <;> simp
  have hQ : ∀ x z,|quantSym (n:=n) (M:=M) g c h x z| ≤ ∑ i,∑ j,G i*(if cond i j x z then C i j else 0) := by
    intro x z
    rw [quantSym_entry]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,← mul_sum]
    have g1 : |(1/2)*(g i ((lay x:ℝ)/n)+g i ((lay z:ℝ)/n))| ≤ G i := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      have := abs_add_le (g i ((lay x:ℝ)/n)) (g i ((lay z:ℝ)/n))
      linarith [hG i x,hG i z]
    have p1 := polMat_trig_entry (n:=n) (M:=M) (c i) (h i) x z
    exact mul_le_mul g1 p1 (abs_nonneg _) (hG0 i)
  have hW : ∀ i j x z,cond i j x z → wB (n:=n) (M:=M) L x z ≤ a+2*(nx x*nx z) := by
    intro i j x z hc
    have hc1 : (jSite z).1=(jSite x).1-((h i j).1:Fin (n+1)) := by
      have := congrArg Prod.fst hc; simpa [stepOf] using this
    exact wB_step hL hR x z _ (hRh i j) hc1
  have pt : ∀ x z,|y x*quantSym (n:=n) (M:=M) g c h x z*y z*wB L x z| ≤
      ∑ i,∑ j,G i*C i j*(a*(if cond i j x z then (abs (y x))*(abs (y z)) else 0)+
        2*(if cond i j x z then (abs (f x))*(abs (f z)) else 0)) := by
    intro x z
    have w0 := wB_nonneg (n:=n) (M:=M) L x z
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg w0]
    have k1 : (abs (y x))*(abs (quantSym (n:=n) (M:=M) g c h x z))*(abs (y z))*wB L x z ≤
        (abs (y x))*(∑ i,∑ j,G i*(if cond i j x z then C i j else 0))*(abs (y z))*wB L x z := by
      have := hQ x z; have := abs_nonneg (y x); have := abs_nonneg (y z)
      gcongr
    have e : (abs (y x))*(∑ i,∑ j,G i*(if cond i j x z then C i j else 0))*(abs (y z))*wB L x z=
        ∑ i,∑ j,(abs (y x))*(G i*(if cond i j x z then C i j else 0))*(abs (y z))*wB L x z := by
      rw [mul_sum,sum_mul,sum_mul]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum,sum_mul,sum_mul]
    rw [e] at k1
    refine k1.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    by_cases hc : cond i j x z
    · simp only [if_pos hc]
      have hw := hW i j x z hc
      have hf : (abs (f x))*(abs (f z))=nx x*nx z*((abs (y x))*(abs (y z))) := by
        simp only [f,abs_mul]
        rcases hnx x with h1|h1 <;> rcases hnx z with h2|h2 <;> rw [h1,h2] <;> simp
      rw [hf]
      have q := mul_nonneg (mul_nonneg (hG0 i) (hC0 i j)) (mul_nonneg (abs_nonneg (y x)) (abs_nonneg (y z)))
      have := mul_le_mul_of_nonneg_left hw q
      nlinarith
    · simp only [if_neg hc]; simp
  have tot : |∑ x,∑ z,y x*quantSym (n:=n) (M:=M) g c h x z*y z*wB L x z| ≤
      ∑ x,∑ z,∑ i,∑ j,G i*C i j*(a*(if cond i j x z then (abs (y x))*(abs (y z)) else 0)+
        2*(if cond i j x z then (abs (f x))*(abs (f z)) else 0)) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun z _ => pt x z))
  refine tot.trans ?_
  rw [swap4]
  have hT : ∀ i j,∑ x,∑ z,(if cond i j x z then (abs (y x))*(abs (y z)) else 0) ≤ 2*∑ x,y x^2 :=
    fun i j => shift_pair_sum y _
  have hF : ∀ i j,∑ x,∑ z,(if cond i j x z then (abs (f x))*(abs (f z)) else 0) ≤
      2*∑ x,(if faceDepth (jSite x)<R then y x^2 else 0) := fun i j => by
    refine (shift_pair_sum f _).trans (le_of_eq ?_)
    congr 1; refine sum_congr rfl fun x _ => ?_
    simp only [f,nx]; split_ifs <;> ring
  have term : ∀ i j,∑ x,∑ z,G i*C i j*(a*(if cond i j x z then (abs (y x))*(abs (y z)) else 0)+
      2*(if cond i j x z then (abs (f x))*(abs (f z)) else 0)) ≤
      G i*C i j*(4*Real.pi^2*R^2/L^2*∑ x,y x^2+4*∑ x,(if faceDepth (jSite x)<R then y x^2 else 0)) := by
    intro i j
    have e : ∑ x,∑ z,G i*C i j*(a*(if cond i j x z then (abs (y x))*(abs (y z)) else 0)+
        2*(if cond i j x z then (abs (f x))*(abs (f z)) else 0))=
        G i*C i j*(a*∑ x,∑ z,(if cond i j x z then (abs (y x))*(abs (y z)) else 0)+
          2*∑ x,∑ z,(if cond i j x z then (abs (f x))*(abs (f z)) else 0)) := by
      simp only [mul_sum,← sum_add_distrib]
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hG0 i) (hC0 i j))
    have a0 : 0 ≤ a := by positivity
    have := mul_le_mul_of_nonneg_left (hT i j) a0
    have := hF i j
    have ea : a*(2*∑ x,y x^2)=4*Real.pi^2*R^2/L^2*∑ x,y x^2 := by simp only [a]; ring
    linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => term i j).trans (le_of_eq ?_)
  rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,← mul_sum]

/-- **(P1) on one leg** for trigonometric wave-number factors: a nonnegative scalar symbol
`∑_ig_i(x)\Re σ_i(s,k)≥0` (`x∈[0,1]`) gives `⟨y,[a]y⟩≥-ζ‖y‖^2-C\sum_{\text{depth}<R}y^2` for `n≥N`. -/
theorem p1_trig {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (hg : ∀ i,ContinuousOn (g i) (Set.Icc 0 1))
    (c : ι → κ → Bool → ℂ) (h : ι → κ → ℤ × ℤ × ℤ)
    (hpos : ∀ u ∈ Set.Icc (0:ℝ) 1,∀ (s : Bool) (k : SlabWave),0 ≤ ∑ i,g i u*(∑ j,c i j s*pw (h i j) k).re)
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ n ≥ N,∀ M (_ : NeZero M) (y : SlabCoord (Site n M) → ℝ),
      -ζ*∑ x,y x^2-C*∑ x,(if faceDepth (jSite x)<R then y x^2 else 0) ≤ bil (quantSym g c h) y y := by
  set F : ℝ → (ι → ℝ) := fun u i => g i u
  have hF : ContinuousOn F (Set.Icc 0 1) := continuousOn_pi.mpr hg
  obtain ⟨B0,hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  set B := max B0 0
  have hB : ∀ i,∀ u ∈ Set.Icc (0:ℝ) 1,|g i u| ≤ B := fun i u hu =>
    ((norm_le_pi_norm (F u) i).trans (hB0 u hu)).trans (le_max_left _ _)
  have hB' : 0 ≤ B := le_max_right _ _
  set Si := fun i => ∑ j,∑ s,‖c i j s‖
  set S := ∑ i,Si i
  have hSi : ∀ i,0 ≤ Si i := fun i => sum_nonneg fun j _ => sum_nonneg fun s _ => norm_nonneg _
  have hS : 0 ≤ S := sum_nonneg fun i _ => hSi i
  set ε' := ζ/(2*(S+1))
  have hε' : 0<ε' := by positivity
  have hSε : S*ε' ≤ ζ/2 := by
    simp only [ε']; rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hF) ε' hε'
  set R := ∑ i,∑ j,(h i j).1.natAbs
  have hRh : ∀ i j,|(h i j).1| ≤ (R:ℤ) := fun i j => by
    rw [Int.abs_eq_natAbs]
    have : (h i j).1.natAbs ≤ R :=
      (single_le_sum (f:=fun j => (h i j).1.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
        (single_le_sum (f:=fun i => ∑ j,(h i j).1.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact_mod_cast this
  set K := ∑ i,B*Si i
  have hK : 0 ≤ K := sum_nonneg fun i _ => mul_nonneg hB' (hSi i)
  set L : ℕ := ⌈8*Real.pi^2*R^2*K/ζ⌉₊+1
  have hL : 1 ≤ L := by simp [L]
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hLK : K*(4*Real.pi^2*R^2/L^2) ≤ ζ/2 := by
    have l1 : 8*Real.pi^2*R^2*K/ζ ≤ L := by
      simp only [L]; push_cast; linarith [Nat.le_ceil (8*Real.pi^2*R^2*K/ζ)]
    rw [div_le_iff₀ hζ] at l1
    have p : 0 ≤ K*(4*Real.pi^2*R^2) := by positivity
    rw [show K*(4*Real.pi^2*R^2/L^2)=K*(4*Real.pi^2*R^2)/L^2 by ring,div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨R,max (2*R) (⌈(L:ℝ)/δ⌉₊+1),4*K,by positivity,fun n hn M _ y => ?_⟩
  have hn1 : 2*R ≤ n := (le_max_left _ _).trans hn
  have hn2 : ⌈(L:ℝ)/δ⌉₊+1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0:ℝ)<n := by have : 1 ≤ n := by omega
                             exact_mod_cast this
  have hLn : (L:ℝ)/n<δ := by
    have : (L:ℝ)/δ<n := by
      have := Nat.le_ceil ((L:ℝ)/δ)
      have k : ((⌈(L:ℝ)/δ⌉₊+1 : ℕ):ℝ) ≤ n := by exact_mod_cast hn2
      push_cast at k; linarith
    rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hδ] at this; linarith
  have lay01 : ∀ x : SlabCoord (Site n M),((lay x:ℝ)/n) ∈ Set.Icc (0:ℝ) 1 := fun x =>
    ⟨by positivity,by rw [div_le_one hnpos]; exact_mod_cast lay_le x⟩
  -- localization
  rw [ims _ (fun b x => chiB (n:=n) (M:=M) L b x) (chiB_sum hL) y]
  have E := err_bound (n:=n) (M:=M) g c h hL (R:=R) (by omega) hRh (G:=fun _ => B) (fun i x => hB i _ (lay01 x)) y
  have Ee : ∑ x,∑ z,y x*quantSym (n:=n) (M:=M) g c h x z*y z*((1/2)*∑ b,(chiB L b x-chiB L b z)^2)=
      ∑ x,∑ z,y x*quantSym (n:=n) (M:=M) g c h x z*y z*wB L x z := rfl
  rw [Ee]
  -- frozen blocks
  have blk : ∀ b : Fin (n+2),-S*ε'*∑ x,(chiB (n:=n) (M:=M) L b x*y x)^2 ≤
      bil (quantSym g c h) (fun x => chiB L b x*y x) (fun x => chiB L b x*y x) := by
    intro b
    set xb := clamp01 ((b.val:ℝ)*L/n)
    have xb01 : xb ∈ Set.Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
    have := block_bound (n:=n) (M:=M) g c h (xb:=xb) (hpos xb xb01) (S:=Si)
      (fun i β => trigSym_norm (c i) (h i) β) hε'.le (fun x => chiB L b x*y x) (fun i x => ?_)
    · exact this
    by_cases h0 : chiB (n:=n) (M:=M) L b x=0
    · simp [h0]
    obtain ⟨s1,s2⟩ := pouChi_supp h0
    have hd : dist ((lay x:ℝ)/n) xb<δ := by
      rw [Real.dist_eq]
      have e : (lay x:ℝ)/n=clamp01 ((lay x:ℝ)/n) := (clamp01_of_mem (lay01 x).1 (lay01 x).2).symm
      rw [e]
      refine (clamp01_lip _ _).trans_lt ?_
      rw [show (lay x:ℝ)/n-(b.val:ℝ)*L/n=((lay x:ℝ)/L-b.val)*(L/n) by field_simp,abs_mul,
        abs_of_pos (by positivity : (0:ℝ)<L/n)]
      have : |(lay x:ℝ)/L-b.val|<1 := abs_lt.mpr ⟨by linarith,by linarith⟩
      calc (abs ((lay x:ℝ)/L-b.val))*(L/n)<1*(L/n) := mul_lt_mul_of_pos_right this (by positivity)
        _=L/n := one_mul _
        _<δ := hLn
    have hg' := (dist_le_pi_dist (F ((lay x:ℝ)/n)) (F xb) i).trans_lt (hU _ (lay01 x) _ xb01 hd)
    rw [Real.dist_eq] at hg'
    show ((g i ((lay x:ℝ)/n)-g i xb)*(chiB L b x*y x))^2 ≤ ε'^2*(chiB L b x*y x)^2
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg'.le 2
  have hblk := sum_le_sum fun b (_ : b ∈ (univ : Finset (Fin (n+2)))) => blk b
  have mass : ∑ b : Fin (n+2),∑ x,(chiB (n:=n) (M:=M) L b x*y x)^2=∑ x,y x^2 := by
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [show y x^2=(∑ b,chiB (n:=n) (M:=M) L b x^2)*y x^2 by rw [chiB_sum hL,one_mul],sum_mul]
    exact sum_congr rfl fun b _ => by ring
  rw [← mul_sum,mass] at hblk
  have hy0 : 0 ≤ ∑ x,y x^2 := sum_nonneg fun x _ => sq_nonneg _
  have hf0 : 0 ≤ ∑ x : SlabCoord (Site n M),(if faceDepth (jSite x)<R then y x^2 else 0) :=
    sum_nonneg fun x _ => by split_ifs <;> positivity
  have Kc : (∑ i,(fun _ => B) i*∑ j,∑ s,‖c i j s‖)=K := rfl
  rw [Kc] at E
  have a1 := neg_abs_le (∑ x,∑ z,y x*quantSym (n:=n) (M:=M) g c h x z*y z*wB L x z)
  have a2 : S*ε'*∑ x,y x^2 ≤ ζ/2*∑ x,y x^2 := mul_le_mul_of_nonneg_right hSε hy0
  have a3 : K*(4*Real.pi^2*R^2/L^2*∑ x,y x^2) ≤ ζ/2*∑ x,y x^2 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLK hy0
  nlinarith

end
end SlabHeat3D
