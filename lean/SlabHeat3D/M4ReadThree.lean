import SlabHeat3D.M4ReadTwoTen
import SlabHeat3D.M4VI

/-!
# M4: le:gr-read (iii), the pair terms meeting `I`

growing.tex, proof of le:gr-read (iii): "Write Duhamel's formula relative to
`V^{(I)}`. The difference of generators contains only pairs meeting `I`, at
most `C(j+1)` terms with a factor `ε`; by (ii) and Lemma le:gr-V its reading
is at most `Cε(j+1)‖ϱ‖_{L¹}‖f‖` at every time."

A pair operator `𝖣_{rl}=∑_i(a_ia_i^T)_r(a_ia_i^T)_l` is `E_J` applied to
`w_i=(a_i^T)_r(a_i^T)_lY` with `J={r,l}` (`pairD_insert`), and
`∑_i‖w_i‖²≤La·βa‖Y‖²` (`pair_w_le`). If `J` meets `I` this is case (b)
(`r=1`) or (d) (`r=2`) of (ii), at any slot (`gr_read_two_gb`,
`gr_read_two_gd`); `read_pair` collects both. `gen_diff` writes
`𝖡_j-𝖡^{(I)}=3ε∑_{p meets I}𝖣_p(A_{p_1}+A_{p_2})`, and `read_diff` bounds
the reading of `V^{(I)}(t)(𝖡_j-𝖡^{(I)})`.
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
variable (s : Fin 3 → Fin j) (hs : Injective s)
variable {ι Λ : Type*} [Fintype ι] [Fintype Λ]

theorem single_dot (d : J) : (Pi.single d 1 : J → ℝ) ⬝ᵥ Pi.single d 1=1 := by
  simp [dotProduct,Pi.single_apply]

theorem fin3_third : ∀ a b c d : Fin 3,b ≠ c → a ≠ b → a ≠ c → d ≠ b → d ≠ c → d=a := by
  intro a b c d; have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [ne_eq,Fin.ext_iff]; omega

/-- **Case (b) at any overlapping slot `k`.** -/
theorem gr_read_two_gb (d : J) (k : Fin 3) {u : Fin j} (hu : u ∉ Set.range s) (F : Matrix J J ℝ)
    (c : Fin 3 → ι → J → ℝ) (e0 e1 : Λ → J → ℝ) (w : Λ → Ten J j) {κ β L βe : ℝ}
    (hκ : ∀ i l,|e0 l ⬝ᵥ F.transpose.mulVec (c k i)| ≤ κ)
    (hb : ∀ k',∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c k' i))^2 ≤ β*(v ⬝ᵥ v))
    (hL1 : 1 ≤ L) (hl : ∀ k' i,F.transpose.mulVec (c k' i) ⬝ᵥ F.transpose.mulVec (c k' i) ≤ L)
    (hβe : 0 ≤ βe) (hbe : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e1 l)^2 ≤ βe*(v ⬝ᵥ v)) :
    ∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s F (∑ l,legOp (colMat d (e0 l)) (s k) (legOp (colMat d (e1 l)) u (w l)))) q^2 ≤
      βe*κ^2*(β*L^2)*∑ l,‖w l‖^2 := by
  set c' : Fin 3 → ι → J → ℝ := fun k i => F.transpose.mulVec (c k i)
  set c'' := setCol c' k fun _ => (Pi.single d 1 : J → ℝ)
  set S : Λ → Ten J j →L[ℝ] Ten J j := fun l => legOp (colMat d (e1 l)) u
  have hk : k+1 ≠ k := by fin_cases k <;> decide
  rw [read3_assemble s hs d c c'' _ (fun i l => e0 l ⬝ᵥ c' k i) S w
    (fun l i K => qRead_legOp_rest s d c'' i _ hu K) (fun i ρ => ?_)]
  · refine stack_synth (fun i => qRead s d c'' i) S _ hβe (fun v => ?_) (fun w' => ?_) hκ w
    · rw [sum_norm_qRead s hs]
      refine read3_bessel s hs c'' (k+1) (by linarith) (by simpa [c'',setCol,hk] using hb (k+1))
        (fun k' _ i => ?_) v
      by_cases h : k'=k
      · simp only [c'',setCol,h,if_true,single_dot]; exact hL1
      · simp only [c'',setCol,h,if_false]; exact hl k' i
    · exact synth_insert d e1 hβe hbe u w'
  · simp only [u3]
    rw [read3_three s hs c (fun _ => F),read3_sum]
    exact sum_congr rfl fun l _ => read3_insert s hs c' d (e0 l) k _ i ρ

/-- **Case (d) at any two overlapping slots `k≠k'`.** -/
theorem gr_read_two_gd (d : J) {k k' : Fin 3} (hkk : k ≠ k') (F : Matrix J J ℝ) (c : Fin 3 → ι → J → ℝ)
    (e0 e1 : Λ → J → ℝ) (w : Λ → Ten J j) {μ β βe L : ℝ} (hβe : 0 ≤ βe) (hL : 0 ≤ L)
    (hμ : ∀ i l,|e0 l ⬝ᵥ F.transpose.mulVec (c k i)| ≤ μ)
    (hbe : ∀ v : J → ℝ,∑ l,(v ⬝ᵥ e1 l)^2 ≤ βe*(v ⬝ᵥ v))
    (hl : ∀ k'' i,F.transpose.mulVec (c k'' i) ⬝ᵥ F.transpose.mulVec (c k'' i) ≤ L)
    (hb : ∀ k'',∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c k'' i))^2 ≤ β*(v ⬝ᵥ v)) :
    ∑ q : ι × (Rest s → J),read3 s hs c
        (u3 s F (∑ l,legOp (colMat d (e0 l)) (s k) (legOp (colMat d (e1 l)) (s k') (w l)))) q^2 ≤
      (μ^2*(βe*L))*(β*1^2)*∑ l,‖w l‖^2 := by
  obtain ⟨k0,h0,h0'⟩ : ∃ k0 : Fin 3,k0 ≠ k ∧ k0 ≠ k' := by
    fin_cases k <;> fin_cases k' <;>
      first | exact absurd rfl hkk | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ |
        exact ⟨2,by decide,by decide⟩
  set c' : Fin 3 → ι → J → ℝ := fun k i => F.transpose.mulVec (c k i)
  set ed : ι → J → ℝ := fun _ => (Pi.single d 1 : J → ℝ)
  set c'' := setCol (setCol c' k ed) k' ed
  have hK : 0 ≤ μ^2*(βe*L) := mul_nonneg (sq_nonneg _) (mul_nonneg hβe hL)
  have hc1 : ∀ i,setCol c' k ed k' i=c' k' i := fun i => by simp [setCol,Ne.symm hkk]
  rw [read3_assemble s hs d c c'' _ (fun i l => (e0 l ⬝ᵥ c' k i)*(e1 l ⬝ᵥ c' k' i))
    (fun _ => ContinuousLinearMap.id ℝ _) w (fun l i K => rfl) (fun i ρ => ?_)]
  · simp only [ContinuousLinearMap.id_apply]
    have h := stack_sum (κ:=Real.sqrt (μ^2*(βe*L))) (α:=β*1^2) (fun i => qRead s d c'' i)
      (fun i l => (e0 l ⬝ᵥ c' k i)*(e1 l ⬝ᵥ c' k' i)) (fun v => ?_) (fun i => ?_) w
    · rwa [Real.sq_sqrt hK] at h
    · rw [sum_norm_qRead s hs]
      refine read3_bessel s hs c'' k0 (L:=1) (by norm_num) (by simpa [c'',setCol,h0,h0'] using hb k0)
        (fun k'' hk0 i => ?_) v
      by_cases a1 : k''=k'
      · simp [c'',setCol,a1,ed,single_dot]
      · by_cases a2 : k''=k
        · simp [c'',setCol,a1,a2,ed,single_dot]
        · exact absurd (fin3_third _ _ _ _ hkk h0 h0' a2 a1) hk0
    · rw [Real.sq_sqrt hK]
      refine double_row_sq _ _ (fun l => hμ i l) ?_
      have := hbe (c' k' i)
      simp only [dotProduct_comm (c' k' i)] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hl k' i) hβe)
  · simp only [u3,ContinuousLinearMap.id_apply]
    rw [read3_three s hs c (fun _ => F),read3_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [read3_insert s hs c' d (e0 l) k _ i ρ,read3_insert s hs _ d (e1 l) k' _ i ρ,hc1]
    ring

/-! ### `𝖣_{rl}` as an insertion -/

theorem qm_col_row (d : J) (v : J → ℝ) : qm v=colMat d v*rowMat d v := by
  ext x y; simp [qm,colMat,rowMat,Matrix.mul_apply]

/-- The contracted input `w_i=(a_i^T)_r(a_i^T)_lY` (at the reference label `d`). -/
noncomputable def wP {I : Type*} (d : J) (a : I → J → ℝ) (r l : Fin j) (Y : Ten J j) (i : I) : Ten J j :=
  legOp (rowMat d (a i)) r (legOp (rowMat d (a i)) l Y)

/-- **`𝖣_{rl}Y=E_{\{r,l\}}w`.** -/
theorem pairD_insert {I : Type*} [Fintype I] (d : J) (a : I → J → ℝ) {r l : Fin j} (h : r ≠ l) (Y : Ten J j) :
    pairD a r l Y=∑ i,legOp (colMat d (a i)) r (legOp (colMat d (a i)) l (wP d a r l Y i)) := by
  simp only [pairD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,wP]
  refine sum_congr rfl fun i _ => ?_
  rw [qm_col_row d,← legOp_mul,← legOp_mul]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  have := congrArg (fun T : Ten J j →L[ℝ] Ten J j => T (legOp (rowMat d (a i)) l Y))
    (legOp_comm (rowMat d (a i)) (colMat d (a i)) h)
  simpa only [ContinuousLinearMap.comp_apply] using this

/-- **`∑_i‖w_i‖²≤La·βa‖Y‖²`.** -/
theorem pair_w_le {I : Type*} [Fintype I] (d : J) (a : I → J → ℝ) {βa La : ℝ} (hLa : 0 ≤ La)
    (ha : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ a i)^2 ≤ βa*(v ⬝ᵥ v)) (hal : ∀ i,a i ⬝ᵥ a i ≤ La) (r l : Fin j)
    (Y : Ten J j) : ∑ i,‖wP d a r l Y i‖^2 ≤ La*βa*‖Y‖^2 := by
  have h1 : ∀ i,‖wP d a r l Y i‖^2 ≤ La*‖legOp (rowMat d (a i)) l Y‖^2 := by
    intro i
    refine (norm_sm_le d (a i) r _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    simpa [dotProduct,sq] using hal i
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hLa
  have e : ∀ i,‖legOp (rowMat d (a i)) l Y‖^2=@inner ℝ _ _ (legOp (qm (a i)) l Y) Y :=
    fun i => (inner_qm_eq d (a i) l Y).symm
  rw [sum_congr rfl fun i _ => e i,← sum_inner]
  have e2 : ∑ i,legOp (qm (a i)) l Y=legOp (∑ i,qm (a i)) l Y := by
    rw [legOp_sum,ContinuousLinearMap.sum_apply]
  rw [e2]
  refine inner_legOp_le _ l (fun v => ?_) Y
  have : ∑ c,∑ s,v c*(∑ i,qm (a i)) c s*v s=∑ i,(v ⬝ᵥ a i)^2 := by
    have h3 : ∀ c s,v c*(∑ i,qm (a i)) c s*v s=∑ i,v c*qm (a i) c s*v s := by
      intro c s; rw [Matrix.sum_apply,mul_sum,sum_mul]
    simp_rw [h3]
    rw [sum_congr rfl fun c _ => sum_comm,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [qm_form]; simp only [dotProduct,mul_comm]
  rw [this]
  simpa [dotProduct,sq] using ha v

/-- **The reading of a pair meeting `I`**: `‖D_IU^{⊗3}𝖣_pY‖≤Cϱ‖Y‖` (cases
(b) and (d) of (ii)). -/
theorem read_pair {I : Type*} [Fintype I] (d : J) (a : I → J → ℝ) (F : Matrix J J ℝ) (c : Fin 3 → ι → J → ℝ)
    {κ β L βa La : ℝ} (hκ : ∀ k i l,|a l ⬝ᵥ F.transpose.mulVec (c k i)| ≤ κ)
    (hb : ∀ k,∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c k i))^2 ≤ β*(v ⬝ᵥ v))
    (hL1 : 1 ≤ L) (hl : ∀ k i,F.transpose.mulVec (c k i) ⬝ᵥ F.transpose.mulVec (c k i) ≤ L)
    (hβa : 0 ≤ βa) (ha : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ a i)^2 ≤ βa*(v ⬝ᵥ v)) (hβ : 0 ≤ β) (hLa : 0 ≤ La)
    (hal : ∀ i,a i ⬝ᵥ a i ≤ La) {p : Fin j × Fin j} (hp : p.1 ≠ p.2)
    (hm : p.1 ∈ slotSet s ∨ p.2 ∈ slotSet s) (Y : Ten J j) :
    ∑ q : ι × (Rest s → J),read3 s hs c (u3 s F (pairD a p.1 p.2 Y)) q^2 ≤
      βa*κ^2*(β*L^2)*(La*βa*‖Y‖^2) := by
  have hw := pair_w_le d a hLa ha hal p.1 p.2 Y
  have hK : 0 ≤ βa*κ^2*(β*L^2) := by positivity
  have hb' : ∀ k',∀ v : J → ℝ,∑ i,(v ⬝ᵥ F.transpose.mulVec (c k' i))^2 ≤ β*(v ⬝ᵥ v) := hb
  rw [pairD_insert d a hp]
  by_cases h1 : p.1 ∈ slotSet s
  · obtain ⟨k,-,hk⟩ := mem_image.mp h1
    by_cases h2 : p.2 ∈ slotSet s
    · obtain ⟨k',-,hk'⟩ := mem_image.mp h2
      have hkk : k ≠ k' := fun e => hp (by rw [← hk,← hk',e])
      rw [← hk,← hk']
      refine (gr_read_two_gd s hs d hkk F c a a _ hβa (by linarith) (hκ k) ha hl hb).trans ?_
      rw [← hk,← hk'] at hw
      refine mul_le_mul ?_ hw (by positivity) hK
      have hL2 : L ≤ L^2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hL2 (mul_nonneg (mul_nonneg (sq_nonneg κ) hβa) hβ)
      nlinarith
    · have hu : p.2 ∉ Set.range s := fun ⟨k',hk'⟩ => h2 (mem_image.mpr ⟨k',mem_univ _,hk'⟩)
      rw [← hk]
      refine (gr_read_two_gb s hs d k hu F c a a _ (hκ k) hb hL1 hl hβa ha).trans ?_
      rw [← hk] at hw
      exact mul_le_mul_of_nonneg_left hw hK
  · obtain ⟨k,-,hk⟩ := mem_image.mp (hm.resolve_left h1)
    have hu : p.1 ∉ Set.range s := fun ⟨k',hk'⟩ => h1 (mem_image.mpr ⟨k',mem_univ _,hk'⟩)
    have e : ∑ i,legOp (colMat d (a i)) p.1 (legOp (colMat d (a i)) p.2 (wP d a p.1 p.2 Y i))=
        ∑ i,legOp (colMat d (a i)) p.2 (legOp (colMat d (a i)) p.1 (wP d a p.1 p.2 Y i)) := by
      refine sum_congr rfl fun i _ => ?_
      have := congrArg (fun T : Ten J j →L[ℝ] Ten J j => T (wP d a p.1 p.2 Y i))
        (legOp_comm (colMat d (a i)) (colMat d (a i)) hp)
      simpa only [ContinuousLinearMap.comp_apply] using this
    rw [e,← hk]
    refine (gr_read_two_gb s hs d k hu F c a a _ (hκ k) hb hL1 hl hβa ha).trans ?_
    rw [← hk] at hw
    exact mul_le_mul_of_nonneg_left hw hK

/-! ### The reading as an operator, the difference of generators -/

/-- The three-leg reading `D_I` as an operator into `ℓ²(ι×labels)`. -/
noncomputable def readL (c : Fin 3 → ι → J → ℝ) : Ten J j →L[ℝ] EuclideanSpace ℝ (ι × (Rest s → J)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => WithLp.toLp 2 (read3 s hs c K)
      map_add' := fun K K' => by ext q; simp [read3_add]
      map_smul' := fun a K => by ext q; simp [read3_smulK] }

theorem readL_apply (c : Fin 3 → ι → J → ℝ) (K : Ten J j) (q : ι × (Rest s → J)) :
    readL s hs c K q=read3 s hs c K q := rfl

theorem norm_readL_sq (c : Fin 3 → ι → J → ℝ) (K : Ten J j) :
    ‖readL s hs c K‖^2=∑ q : ι × (Rest s → J),read3 s hs c K q^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs,sq_abs,readL_apply]

variable {I : Type*} [Fintype I] (a : I → J → ℝ) (A : Matrix J J ℝ) (ε : ℝ)

/-- **`𝖡_j-𝖡^{(I)}=3ε∑_{p meets I}𝖣_p(A_{p_1}+A_{p_2})`.** -/
theorem gen_diff : bOp a A ε-bI s a A ε=
    (ε*3) • ∑ p ∈ pairs j \ offPairs s,(pairD a p.1 p.2).comp (legOp A p.1+legOp A p.2) := by
  simp only [bOp,bI,bOpLS,cSum,cSumL,pOp,pOpS]
  rw [← sum_sdiff (offPairs_sub s)]
  module

theorem meets_of_mem {p : Fin j × Fin j} (hp : p ∈ pairs j \ offPairs s) :
    p.1 ∈ slotSet s ∨ p.2 ∈ slotSet s := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  by_contra h
  push_neg at h
  exact h2 (mem_filter.mpr ⟨h1,h⟩)

/-- **The reading of `V^{(I)}(t)(𝖡_j-𝖡^{(I)})`**, pointwise in time:
`‖D_IV^{(I)}(t)(𝖡_j-𝖡^{(I)})K‖≤‖e^{t𝖡_rest}‖·3|ε|N√K_p·2c₀‖K‖`, `N` the
number of pairs meeting `I`, `√K_p` the bound of (ii) at time `t`. -/
theorem read_diff (hs : Injective s) (d : J) (c : Fin 3 → ι → J → ℝ) (t : ℝ)
    {κ β L βa La c₀ : ℝ} (hκ : ∀ k i l,|a l ⬝ᵥ (flowMat A t).transpose.mulVec (c k i)| ≤ κ)
    (hb : ∀ k,∀ v : J → ℝ,∑ i,(v ⬝ᵥ (flowMat A t).transpose.mulVec (c k i))^2 ≤ β*(v ⬝ᵥ v))
    (hL1 : 1 ≤ L) (hl : ∀ k i,(flowMat A t).transpose.mulVec (c k i) ⬝ᵥ (flowMat A t).transpose.mulVec (c k i) ≤ L)
    (hβa : 0 ≤ βa) (ha : ∀ v : J → ℝ,∑ i,(v ⬝ᵥ a i)^2 ≤ βa*(v ⬝ᵥ v)) (hβ : 0 ≤ β) (hLa : 0 ≤ La)
    (hal : ∀ i,a i ⬝ᵥ a i ≤ La) (hc₀ : ∀ (r : Fin j) (y : Ten J j),‖legOp A r y‖ ≤ c₀*‖y‖) (K : Ten J j) :
    ‖readL s hs c (NormedSpace.exp (t • bI s a A ε) ((bOp (j:=j) a A ε-bI s a A ε) K))‖ ≤
      ‖NormedSpace.exp (t • bRest s a A ε)‖*
        (|ε*3| *(pairs j \ offPairs s).card*(Real.sqrt (βa*κ^2*(β*L^2)*(La*βa))*(2*c₀)))*‖K‖ := by
  set F := flowMat A t
  set T : Ten J j →L[ℝ] EuclideanSpace ℝ (ι × (Rest s → J)) :=
    (readL s hs c).comp ((legOp F (s 0)).comp ((legOp F (s 1)).comp (legOp F (s 2))))
  set Kp := βa*κ^2*(β*L^2)*(La*βa)
  have hKp : 0 ≤ Kp := by positivity
  have h1 : ‖readL s hs c (NormedSpace.exp (t • bI s a A ε) ((bOp (j:=j) a A ε-bI s a A ε) K))‖ ≤
      ‖NormedSpace.exp (t • bRest s a A ε)‖*‖T ((bOp (j:=j) a A ε-bI s a A ε) K)‖ := by
    have := read3_vI s a A ε hs d c t ((bOp (j:=j) a A ε-bI s a A ε) K)
    rw [← norm_readL_sq,← norm_readL_sq,← mul_pow] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hp : ∀ p ∈ pairs j \ offPairs s,‖T ((pairD a p.1 p.2).comp (legOp A p.1+legOp A p.2) K)‖ ≤
      Real.sqrt Kp*(2*c₀)*‖K‖ := by
    intro p hp
    set Y := (legOp A p.1+legOp A p.2) K
    have hY : ‖Y‖ ≤ 2*c₀*‖K‖ := by
      have e : Y=legOp A p.1 K+legOp A p.2 K := rfl
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith [hc₀ p.1 K,hc₀ p.2 K]
    have hr := read_pair s hs d a F c hκ hb hL1 hl hβa ha hβ hLa hal (pairs_ne (mem_sdiff.mp hp).1)
      (meets_of_mem s hp) Y
    have e : T ((pairD a p.1 p.2).comp (legOp A p.1+legOp A p.2) K)=readL s hs c (u3 s F (pairD a p.1 p.2 Y)) := rfl
    rw [e]
    have hn : ‖readL s hs c (u3 s F (pairD a p.1 p.2 Y))‖ ≤ Real.sqrt Kp*‖Y‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _),norm_readL_sq,← Real.sqrt_sq (norm_nonneg Y),← Real.sqrt_mul hKp]
      exact Real.sqrt_le_sqrt (by simpa only [Kp,mul_assoc] using hr)
    calc _ ≤ Real.sqrt Kp*‖Y‖ := hn
      _ ≤ Real.sqrt Kp*(2*c₀*‖K‖) := mul_le_mul_of_nonneg_left hY (Real.sqrt_nonneg _)
      _ = _ := by ring
  rw [gen_diff,ContinuousLinearMap.smul_apply,map_smul,norm_smul,ContinuousLinearMap.sum_apply,map_sum,
    Real.norm_eq_abs]
  calc |ε*3| *‖∑ p ∈ pairs j \ offPairs s,T ((pairD a p.1 p.2).comp (legOp A p.1+legOp A p.2) K)‖
      ≤ |ε*3| *∑ p ∈ pairs j \ offPairs s,Real.sqrt Kp*(2*c₀)*‖K‖ :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hp)) (abs_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end SlabHeat3D.Tensor
