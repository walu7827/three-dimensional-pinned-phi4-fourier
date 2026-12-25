import SlabHeat3D.M4DirKc

/-!
# M4, pr:dir-energy: bounds of the corrected weight `S_n`

`dir_transport_tenC` uses `S_n=S_s+\frac1n\mathrm{sym}K_c` with `\frac12\le S_s\le\frac32` and
`|y^TK_cy|\le κ|y|^2`, `κ/n\le\frac14`. The per-level assembly (`dir_level_combine` with `level_hK`,
`face_pay_c`, `sum_wLeg_sub_norm`) needs `S_n\ge0`, `\frac14\le S_n\le\frac74`, `‖S_n‖,‖S_s‖\le\frac74` and
`‖S_n-S_s‖\le κ/n`. The operator norms come from the quadratic forms by polarization (`sym_norm_le`).
-/

namespace SlabHeat3D
open Finset Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

theorem bil_eq_dot (A : Matrix J J ℝ) (x z : J → ℝ) : bil A x z=x ⬝ᵥ (A *ᵥ z) := by
  simp only [bil,dotProduct,mulVec,mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem bil_vec_add (A : Matrix J J ℝ) (x x' z : J → ℝ) : bil A (x+x') z=bil A x z+bil A x' z := by
  simp only [bil_eq_dot,add_dotProduct]

theorem bil_vec_add' (A : Matrix J J ℝ) (x z z' : J → ℝ) : bil A x (z+z')=bil A x z+bil A x z' := by
  simp only [bil_eq_dot,mulVec_add,dotProduct_add]

theorem bil_vec_neg' (A : Matrix J J ℝ) (x z : J → ℝ) : bil A x (-z)=-bil A x z := by
  simp only [bil_eq_dot,mulVec_neg,dotProduct_neg]

theorem bil_vec_neg (A : Matrix J J ℝ) (x z : J → ℝ) : bil A (-x) z=-bil A x z := by
  simp only [bil_eq_dot,neg_dotProduct]

theorem bil_vec_smul (A : Matrix J J ℝ) (s : ℝ) (x z : J → ℝ) : bil A (s • x) z=s*bil A x z := by
  simp only [bil_eq_dot,smul_dotProduct,smul_eq_mul]

theorem sq_sum_add_sub (x z : J → ℝ) :
    ∑ a,(x+z) a^2+∑ a,(x-z) a^2=2*(∑ a,x a^2+∑ a,z a^2) := by
  simp only [Pi.add_apply,Pi.sub_apply,mul_add,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- **Polarization**: for symmetric `A` with `|y^TAy|\le c|y|^2`, `x^TAz\le\frac c2(|x|^2+|z|^2)`. -/
theorem bil_polar {A : Matrix J J ℝ} (hA : Aᵀ=A) {c : ℝ} (hb : ∀ y,|bil A y y| ≤ c*∑ a,y a^2) (x z : J → ℝ) :
    bil A x z ≤ c/2*(∑ a,x a^2+∑ a,z a^2) := by
  have hs : bil A z x=bil A x z := by rw [← bil_transpose,hA]
  have e : bil A (x+z) (x+z)-bil A (x-z) (x-z)=4*bil A x z := by
    rw [sub_eq_add_neg x z,bil_vec_add,bil_vec_add',bil_vec_add',bil_vec_add,bil_vec_add',bil_vec_add',
      bil_vec_neg,bil_vec_neg',bil_vec_neg,bil_vec_neg',hs]
    ring
  have h1 := (abs_le.mp (hb (x+z))).2
  have h2 := (abs_le.mp (hb (x-z))).1
  have k : c*∑ a,(x+z) a^2+c*∑ a,(x-z) a^2=2*c*(∑ a,x a^2+∑ a,z a^2) := by
    rw [← mul_add,sq_sum_add_sub]; ring
  linarith

/-- **The operator norm of a symmetric matrix from its quadratic form.** -/
theorem sym_norm_le {A : Matrix J J ℝ} (hA : Aᵀ=A) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ y,|bil A y y| ≤ c*∑ a,y a^2) :
    ‖A‖ ≤ c := by
  have key : ∀ y : J → ℝ,∑ a,(A *ᵥ y) a^2 ≤ c^2*∑ a,y a^2 := by
    intro y
    set v := A *ᵥ y
    set V := ∑ a,v a^2
    set Y := ∑ a,y a^2
    have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
    have hY : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
    have hvv : bil A v y=V := by rw [bil_eq_dot]; simp only [V,dotProduct,sq]; rfl
    have gen : ∀ s : ℝ,s*V ≤ c/2*(s^2*V+Y) := by
      intro s
      have := bil_polar hA hb (s • v) y
      rw [bil_vec_smul,hvv] at this
      have e : ∑ a,(s • v) a^2=s^2*V := by
        simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]; rfl
      rw [e] at this; exact this
    rcases hc.eq_or_lt with h0|hpos
    · have := gen 1; rw [← h0] at this ⊢; nlinarith
    · have := gen (1/c)
      have e1 : 1/c*V=V/c := by ring
      have e2 : c/2*((1/c)^2*V+Y)=V/(2*c)+c*Y/2 := by field_simp
      rw [e1,e2] at this
      have : V/(2*c) ≤ c*Y/2 := by
        have : V/c=V/(2*c)+V/(2*c) := by field_simp; ring
        linarith
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro y
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,ofLp_toEuclideanCLM]
  simp only [Real.norm_eq_abs,sq_abs]
  exact key y.ofLp

theorem bil_symP_eq (A : Matrix J J ℝ) (y : J → ℝ) : bil (symP A) y y=bil A y y := by
  unfold symP; rw [bil_smul,bil_add,bil_transpose]; ring

theorem bil_one_eq (y : J → ℝ) : bil (1 : Matrix J J ℝ) y y=∑ a,y a^2 := by
  rw [bil_eq_dot,one_mulVec]; simp only [dotProduct,sq]

/-- **The bounds of the corrected weight**: if `\frac12\le S_s\le\frac32` (symmetric) and
`|y^TKy|\le κ|y|^2` with `κ/N\le\frac14`, then `S_n=S_s+\frac1N\mathrm{sym}K` is symmetric with
`\frac14\le S_n\le\frac74`, `‖S_s‖\le\frac74`, `‖S_n‖\le\frac74` and `‖S_n-S_s‖\le κ/N`. -/
theorem sn_bounds {Ss K : Matrix J J ℝ} (hT : Ssᵀ=Ss) (hlo : (Ss-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-Ss).PosSemidef) {κ N : ℝ} (hκ : 0 ≤ κ) (hN : 0<N)
    (hK : ∀ y,|bil K y y| ≤ κ*∑ a,y a^2) (hκn : κ/N ≤ 1/4) :
    let Sn := Ss+(1/N) • symP K
    Snᵀ=Sn ∧ Sn.PosSemidef ∧ (Sn-(1/4:ℝ) • (1 : Matrix J J ℝ)).PosSemidef ∧
      ((7/4:ℝ) • (1 : Matrix J J ℝ)-Sn).PosSemidef ∧ ‖Ss‖ ≤ 7/4 ∧ ‖Sn‖ ≤ 7/4 ∧ ‖Sn-Ss‖ ≤ κ/N := by
  intro Sn
  have h1T : (1 : Matrix J J ℝ)ᵀ=1 := transpose_one
  have qS : ∀ y,(1/2)*∑ a,y a^2 ≤ bil Ss y y ∧ bil Ss y y ≤ (3/2)*∑ a,y a^2 := by
    intro y
    have a := hlo.dotProduct_mulVec_nonneg y
    have b := hup.dotProduct_mulVec_nonneg y
    rw [star_trivial,← bil_eq_dot,bil_sub,bil_smul,bil_one_eq] at a b
    exact ⟨by linarith,by linarith⟩
  have qK : ∀ y,|bil ((1/N) • symP K) y y| ≤ κ/N*∑ a,y a^2 := by
    intro y
    rw [bil_smul,bil_symP_eq,abs_mul,abs_of_pos (by positivity : (0:ℝ)<1/N)]
    have := hK y
    calc 1/N*|bil K y y| ≤ 1/N*(κ*∑ a,y a^2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hSnT : Snᵀ=Sn := by
    simp only [Sn,transpose_add,transpose_smul,hT,symP_tr]
  have qn : ∀ y,bil Sn y y=bil Ss y y+bil ((1/N) • symP K) y y := fun y => bil_add _ _ y y
  have hY : ∀ y : J → ℝ,0 ≤ ∑ a,y a^2 := fun y => sum_nonneg fun _ _ => sq_nonneg _
  have lo : ∀ y,(1/4)*∑ a,y a^2 ≤ bil Sn y y := by
    intro y
    have := (abs_le.mp (qK y)).1
    have := (qS y).1
    have := mul_le_mul_of_nonneg_right hκn (hY y)
    rw [qn]; nlinarith
  have up : ∀ y,bil Sn y y ≤ (7/4)*∑ a,y a^2 := by
    intro y
    have := (abs_le.mp (qK y)).2
    have := (qS y).2
    have := mul_le_mul_of_nonneg_right hκn (hY y)
    rw [qn]; nlinarith
  have sA : ∀ (A : Matrix J J ℝ) (c : ℝ),Aᵀ=A → (A-c • 1)ᵀ=A-c • 1 ∧ (c • 1-A)ᵀ=c • 1-A :=
    fun A c hA => ⟨by rw [transpose_sub,hA,transpose_smul,h1T],by rw [transpose_sub,hA,transpose_smul,h1T]⟩
  refine ⟨hSnT,psd_of_bil hSnT fun y => by have := lo y; have := hY y; nlinarith,
    psd_of_bil (sA _ _ hSnT).1 fun y => by rw [bil_sub,bil_smul,bil_one_eq]; linarith [lo y],
    psd_of_bil (sA _ _ hSnT).2 fun y => by rw [bil_sub,bil_smul,bil_one_eq]; linarith [up y],?_,?_,?_⟩
  · refine sym_norm_le hT (by norm_num) fun y => abs_le.mpr ⟨?_,?_⟩
    · have := (qS y).1; have := hY y; nlinarith
    · have := (qS y).2; have := hY y; nlinarith
  · refine sym_norm_le hSnT (by norm_num) fun y => abs_le.mpr ⟨?_,?_⟩
    · have := lo y; have := hY y; nlinarith
    · exact up y
  · have e : Sn-Ss=(1/N) • symP K := by simp only [Sn]; abel
    rw [e]
    exact sym_norm_le (by rw [transpose_smul,symP_tr]) (by positivity) qK

/-- **The weighted norm from below**: if `S\ge q` with `q\ge0`, then `N^S\ge q^j‖Z‖^2`. -/
theorem N_lower_pow {j : ℕ} {S : Matrix J J ℝ} (hS : S.PosSemidef) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : (S-q • (1 : Matrix J J ℝ)).PosSemidef) (Z : Tensor.Ten J j) :
    q^j*‖Z‖^2 ≤ inner ℝ (prodOp (fun _ => S) Z) Z := by
  have hb : ∀ y,q*bil (1 : Matrix J J ℝ) y y-bil (0 : Matrix J J ℝ) y y ≤ bil S y y := by
    intro y
    have a := hq.dotProduct_mulVec_nonneg y
    rw [star_trivial,← bil_eq_dot,bil_sub,bil_smul] at a
    have : bil (0 : Matrix J J ℝ) y y=0 := by simp [bil]
    linarith
  have step : ∀ k (hk : k < j),q*inner ℝ (prodOp (chainW S k) Z) Z ≤ inner ℝ (prodOp (chainW S (k+1)) Z) Z := by
    intro k hk
    have h := chain_step hS hb k hk Z
    have hT : ∀ h,(chainW (j:=j) S k h).PosSemidef := fun h => by
      unfold chainW; split_ifs; exacts [hS,PosSemidef.one]
    obtain ⟨Y,hY⟩ := prod_factor hT ⟨k,hk⟩ Z
    have z : inner ℝ (prodOp (Function.update (chainW S k) ⟨k,hk⟩ 0) Z) Z=0 := by
      rw [hY]
      have : Tensor.legOp (0 : Matrix J J ℝ) ⟨k,hk⟩ Y=0 := by
        have e : Tensor.legOp (0 : Matrix J J ℝ) ⟨k,hk⟩=0 := by ext K a; simp
        rw [e]; rfl
      rw [this,inner_zero_right]
    linarith
  have ind : ∀ k ≤ j,q^k*‖Z‖^2 ≤ inner ℝ (prodOp (chainW S k) Z) Z := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : chainW (j:=j) S 0=fun _ => 1 := by funext h; simp [chainW]
      rw [h0,prodOp_ones,real_inner_self_eq_norm_sq]; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := step k (by omega)
      rw [pow_succ]
      nlinarith
  have hj : chainW (j:=j) S j=fun _ => S := by funext h; simp [chainW,h.2]
  have := ind j le_rfl
  rwa [hj] at this

end
end SlabHeat3D
