import SlabHeat3D.M4ReadAdj
import SlabHeat3D.M4Pairing
import SlabHeat3D.M4Duhamel

/-!
# M4: le:gr-read (iv), the tensor structure

growing.tex, proof of le:gr-read (iv): "Write the operator as `A(t)⊗B(t)`
with `A(t)=D_IU_I(t)^{⊗3}` and `B(t)=V_{j-3}(t)E_J`. Put `A(t)` on the input
and `B(t)^*` on the test side and pair in the common space of reading labels
and unread legs. The first is square integrable by (i), the second by the
adjoint form of (iii), and Cauchy–Schwarz in time gives the bound. Neither
the initial nor the test tensor needs to be a product."

* `insJ` — `E_J`: equal-site columns inserted at the slots `J` (reference
  label `d`), summed over the site; `inner_insJ`: `E_J^*` is the reading
  `qRead` at `J`.
* `liftG`, `inner_readL` — the test vector `g` of the reading space as a
  family of tensors (reading labels at `d`), `⟨g,D_IK⟩=∑_i⟨G_i,qRead_iK⟩`.
* `pair_iv` — `⟨g,D_IV^{(I)}(t)E_Jw⟩=∑_{i,l}⟨E_J^*V_{j-3}(t)^*G_i,
  qRead_iU(t)^{⊗3}w_l⟩` (`A(t)` on the input, `B(t)^*` on the test side).
* `time_pairing2` — Cauchy–Schwarz in time for the pairing of two square
  integrable families (homogeneous maps into a common space).
* `gr_read_four` — (iv) from (i) and the adjoint form of (iii).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable (s : Fin 3 → Fin j) (hs : Injective s)

/-- An operator commuting with the slot one-leg operators passes through `qRead`. -/
theorem qRead_comm {ι : Type*} (d : J) (c : Fin 3 → ι → J → ℝ) (i : ι) (T : Ten J j →L[ℝ] Ten J j)
    (hT : ∀ (M : Matrix J J ℝ) (k : Fin 3),T.comp (legOp M (s k))=(legOp M (s k)).comp T) (G : Ten J j) :
    qRead s d c i (T G)=T (qRead s d c i G) := by
  simp only [qRead,ContinuousLinearMap.comp_apply]
  have h0 := congrArg (fun F => F (legOp (rowMat d (c 1 i)) (s 1) (legOp (rowMat d (c 2 i)) (s 2) G)))
    (hT (rowMat d (c 0 i)) 0)
  have h1 := congrArg (fun F => F (legOp (rowMat d (c 2 i)) (s 2) G)) (hT (rowMat d (c 1 i)) 1)
  have h2 := congrArg (fun F => F G) (hT (rowMat d (c 2 i)) 2)
  simp only [ContinuousLinearMap.comp_apply] at h0 h1 h2
  rw [← h2,← h1,← h0]

/-! ### The test side -/

variable {ι : Type*} [Fintype ι]

/-- `G_i`: the `i`-th row of a test vector of the reading space, as a tensor
with the read slots at the reference label. -/
noncomputable def liftG (d : J) (g : EuclideanSpace ℝ (ι × (Rest s → J))) (i : ι) : Ten J j :=
  WithLp.toLp 2 fun a => if (splitE s hs a).1=(fun _ => d) then g (i,(splitE s hs a).2) else 0

theorem liftG_apply (d : J) (g : EuclideanSpace ℝ (ι × (Rest s → J))) (i : ι) (y : Fin 3 → J) (ρ : Rest s → J) :
    (liftG s hs d g i).ofLp ((splitE s hs).symm (y,ρ))=if y=(fun _ => d) then g (i,ρ) else 0 := by
  simp [liftG]

theorem liftG_add (d : J) (g g' : EuclideanSpace ℝ (ι × (Rest s → J))) (i : ι) :
    liftG s hs d (g+g') i=liftG s hs d g i+liftG s hs d g' i := by
  ext a; simp only [liftG,PiLp.add_apply]; split_ifs <;> simp

theorem liftG_smul (d : J) (r : ℝ) (g : EuclideanSpace ℝ (ι × (Rest s → J))) (i : ι) :
    liftG s hs d (r • g) i=r • liftG s hs d g i := by
  ext a; simp only [liftG,PiLp.smul_apply,smul_eq_mul]; split_ifs <;> simp

theorem inner_liftG (d : J) (g : EuclideanSpace ℝ (ι × (Rest s → J))) (i : ι) (X : Ten J j) :
    ⟪liftG s hs d g i, X⟫=∑ ρ : Rest s → J,g (i,ρ)*X.ofLp ((splitE s hs).symm ((fun _ => d),ρ)) := by
  rw [PiLp.inner_apply,sum_splitE s hs]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [liftG_apply,RCLike.inner_apply,conj_trivial]
  rw [sum_eq_single (fun _ => d)]
  · simp only [liftG_apply,if_true]; exact RCLike.inner_apply' _ _
  · intro y _ hy; simp [hy]
  · simp

theorem norm_liftG (d : J) (g : EuclideanSpace ℝ (ι × (Rest s → J))) :
    ∑ i,‖liftG s hs d g i‖^2=‖g‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_sq_splitE s hs]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [liftG_apply]
  rw [sum_eq_single (fun _ => d)]
  · simp [sq_abs]
  · intro y _ hy; simp [hy]
  · simp

/-- **`⟨g,D_IK⟩=∑_i⟨G_i,qRead_iK⟩`.** -/
theorem inner_readL (d : J) (c : Fin 3 → ι → J → ℝ) (g : EuclideanSpace ℝ (ι × (Rest s → J))) (K : Ten J j) :
    ⟪g, readL s hs c K⟫=∑ i,⟪liftG s hs d g i, qRead s d c i K⟫ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_liftG]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [readL_apply,qRead_apply s hs,if_true,prod_const_one,one_mul]; exact RCLike.inner_apply' _ _

/-! ### `E_J` and its adjoint -/

variable (sJ : Fin 3 → Fin j)

/-- **`E_J`**: equal-site columns `e_k(l)` inserted at the slots `J`, summed over the site `l`. -/
noncomputable def insJ {Λ : Type*} [Fintype Λ] (d : J) (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) : Ten J j :=
  ∑ l,legOp (colMat d (e 2 l)) (sJ 2) (legOp (colMat d (e 1 l)) (sJ 1) (legOp (colMat d (e 0 l)) (sJ 0) (z l)))

theorem colMat_transpose (d : J) (v : J → ℝ) : (colMat d v).transpose=rowMat d v := by
  ext x y; simp [colMat,rowMat]

variable {Λ : Type*} [Fintype Λ]

/-- **`E_J^*` is the reading at `J`.** -/
theorem inner_insJ (d : J) (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) (Y : Ten J j) :
    ⟪insJ sJ d e z, Y⟫=∑ l,⟪z l, qRead sJ d e l Y⟫ := by
  simp only [insJ,sum_inner]
  refine sum_congr rfl fun l _ => ?_
  rw [inner_legOp,inner_legOp,inner_legOp,colMat_transpose,colMat_transpose,colMat_transpose]
  rfl

theorem legOp_insJ (d : J) (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) (M : Matrix J J ℝ) {r : Fin j}
    (hr : ∀ k,sJ k ≠ r) : legOp M r (insJ sJ d e z)=insJ sJ d e (fun l => legOp M r (z l)) := by
  simp only [insJ,map_sum]
  refine sum_congr rfl fun l _ => ?_
  have c2 := congrArg (fun T : Ten J j →L[ℝ] Ten J j =>
    T (legOp (colMat d (e 1 l)) (sJ 1) (legOp (colMat d (e 0 l)) (sJ 0) (z l)))) (legOp_comm M (colMat d (e 2 l)) (hr 2).symm)
  have c1 := congrArg (fun T : Ten J j →L[ℝ] Ten J j => T (legOp (colMat d (e 0 l)) (sJ 0) (z l)))
    (legOp_comm M (colMat d (e 1 l)) (hr 1).symm)
  have c0 := congrArg (fun T : Ten J j →L[ℝ] Ten J j => T (z l)) (legOp_comm M (colMat d (e 0 l)) (hr 0).symm)
  simp only [ContinuousLinearMap.comp_apply] at c0 c1 c2
  rw [c2,c1,c0]

theorem qRead_insJ (hdis : ∀ k,sJ k ∉ Set.range s) (d : J) (c : Fin 3 → ι → J → ℝ) (i : ι)
    (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) :
    qRead s d c i (insJ sJ d e z)=insJ sJ d e (fun l => qRead s d c i (z l)) := by
  simp only [insJ,map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [qRead_legOp_rest s d c i _ (hdis 2),qRead_legOp_rest s d c i _ (hdis 1),qRead_legOp_rest s d c i _ (hdis 0)]

theorem u3_insJ (hdis : ∀ k,sJ k ∉ Set.range s) (F : Matrix J J ℝ) (d : J) (e : Fin 3 → Λ → J → ℝ)
    (z : Λ → Ten J j) : u3 s F (insJ sJ d e z)=insJ sJ d e (fun l => u3 s F (z l)) := by
  have h : ∀ k k',sJ k ≠ s k' := fun k k' e => hdis k ⟨k',e.symm⟩
  simp only [u3]
  rw [legOp_insJ sJ d e _ F (fun k => h k 2),legOp_insJ sJ d e _ F (fun k => h k 1),
    legOp_insJ sJ d e _ F (fun k => h k 0)]

/-! ### The pairing identity -/

variable {I : Type*} [Fintype I] (a : I → J → ℝ) (A : Matrix J J ℝ) (ε : ℝ)

/-- **`⟨g,D_IV^{(I)}(t)E_Jw⟩=∑_{i,l}⟨E_J^*V_{j-3}(t)^*G_i, qRead_iU(t)^{⊗3}w_l⟩`.** -/
theorem pair_iv (hdis : ∀ k,sJ k ∉ Set.range s) (d : J) (c : Fin 3 → ι → J → ℝ) (e : Fin 3 → Λ → J → ℝ)
    (t : ℝ) (w : Λ → Ten J j) (g : EuclideanSpace ℝ (ι × (Rest s → J))) :
    ⟪g, readL s hs c (NormedSpace.exp (t • bI s a A ε) (insJ sJ d e w))⟫=
      ∑ i,∑ l,⟪qRead sJ d e l (NormedSpace.exp (t • tOpLS a (restSet s) (offPairs s) A ε) (liftG s hs d g i)),
        qRead s d c i (u3 s (flowMat A t) (w l))⟫ := by
  rw [inner_readL s hs d]
  refine sum_congr rfl fun i _ => ?_
  have hv : NormedSpace.exp (t • bI s a A ε) (insJ sJ d e w)=
      NormedSpace.exp (t • bRest s a A ε) (u3 s (flowMat A t) (insJ sJ d e w)) := by
    rw [vI_factor s a A ε hs t]; rfl
  rw [hv,qRead_comm s d c i _ (fun M k => expRest_comm_slot s a A ε t M k),u3_insJ s sJ hdis,
    qRead_insJ s sJ hdis,real_inner_comm,bRest,inner_exp_tOpLS a _ A ε (offPairs_sub s),inner_insJ]
  exact sum_congr rfl fun l _ => real_inner_comm _ _

end SlabHeat3D.Tensor

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set

variable {H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Cauchy–Schwarz in time** for `⟨T(t)g,P(t)f⟩`: if `∫_0^h‖P(t)f‖²≤C₁‖f‖²`
and `∫_0^h‖T(t)g‖²≤C₂‖g‖²`, then `∫_0^h|w⟨T(t)g,P(t)f⟩|≤((C₁+C₂)/2)‖f‖‖g‖`
for any continuous weight `|w|≤1`. -/
theorem time_pairing2 (P : ℝ → H → K) (T : ℝ → G → K) (hPs : ∀ t (r : ℝ) f,P t (r • f)=r • P t f)
    (hTs : ∀ t (r : ℝ) g,T t (r • g)=r • T t g) (hP : ∀ f,Continuous fun t => P t f)
    (hT : ∀ g,Continuous fun t => T t g) (w : ℝ → ℝ) (hw : Continuous w) {h C₁ C₂ : ℝ} (hh : 0 ≤ h)
    (hw1 : ∀ t ∈ Icc 0 h,|w t| ≤ 1) (h1 : ∀ f,∫ t in (0)..h,‖P t f‖^2 ≤ C₁*‖f‖^2)
    (h2 : ∀ g,∫ t in (0)..h,‖T t g‖^2 ≤ C₂*‖g‖^2) (f : H) (g : G) :
    ∫ t in (0)..h,|w t*⟪T t g, P t f⟫| ≤ (C₁+C₂)/2*‖f‖*‖g‖ := by
  have cL : Continuous fun t => |w t*⟪T t g, P t f⟫| := (hw.mul ((hT g).inner (hP f))).abs
  have P0 : ∀ t,P t 0=0 := fun t => by simpa using hPs t 0 0
  have T0 : ∀ t,T t 0=0 := fun t => by simpa using hTs t 0 0
  by_cases hf : f=0
  · subst hf; simp [P0]
  by_cases hg : g=0
  · subst hg; simp [T0]
  have nf : 0<‖f‖ := norm_pos_iff.mpr hf
  have ng : 0<‖g‖ := norm_pos_iff.mpr hg
  set u := ‖f‖⁻¹ • f
  set v := ‖g‖⁻¹ • g
  have hu : f=‖f‖ • u := by simp [u,smul_smul,mul_inv_cancel₀ nf.ne']
  have hv : g=‖g‖ • v := by simp [v,smul_smul,mul_inv_cancel₀ ng.ne']
  have nu : ‖u‖=1 := by simp [u,norm_smul,inv_mul_cancel₀ nf.ne']
  have nv : ‖v‖=1 := by simp [v,norm_smul,inv_mul_cancel₀ ng.ne']
  have hpt : ∀ t ∈ Icc 0 h,|w t*⟪T t g, P t f⟫| ≤ ‖f‖*‖g‖*((‖P t u‖^2+‖T t v‖^2)/2) := by
    intro t ht
    have e : ⟪T t g, P t f⟫=‖f‖*‖g‖*⟪T t v, P t u⟫ := by
      have e1 : T t g=‖g‖ • T t v := by rw [← hTs,← hv]
      have e2 : P t f=‖f‖ • P t u := by rw [← hPs,← hu]
      rw [e1,e2,real_inner_smul_left,real_inner_smul_right]; ring
    rw [e,abs_mul,abs_mul,abs_of_pos (mul_pos nf ng)]
    have cs := abs_real_inner_le_norm (T t v) (P t u)
    have am : ‖T t v‖*‖P t u‖ ≤ (‖P t u‖^2+‖T t v‖^2)/2 := by
      nlinarith [sq_nonneg (‖T t v‖-‖P t u‖)]
    have hfg := mul_pos nf ng
    have hwt := hw1 t ht
    calc |w t| * (‖f‖*‖g‖*|⟪T t v, P t u⟫|) ≤ 1*(‖f‖*‖g‖*|⟪T t v, P t u⟫|) :=
          mul_le_mul_of_nonneg_right hwt (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (cs.trans am) hfg.le
  have cR : Continuous fun t => ‖f‖*‖g‖*((‖P t u‖^2+‖T t v‖^2)/2) :=
    continuous_const.mul (((((hP u).norm.pow 2).add ((hT v).norm.pow 2))).div_const 2)
  calc ∫ t in (0)..h,|w t*⟪T t g, P t f⟫|
      ≤ ∫ t in (0)..h,‖f‖*‖g‖*((‖P t u‖^2+‖T t v‖^2)/2) :=
        integral_mono_on hh (cL.intervalIntegrable _ _) (cR.intervalIntegrable _ _) hpt
    _ = ‖f‖*‖g‖*(((∫ t in (0)..h,‖P t u‖^2)+∫ t in (0)..h,‖T t v‖^2)/2) := by
        rw [integral_const_mul,integral_div,integral_add (((hP u).norm.pow 2).intervalIntegrable _ _)
          (((hT v).norm.pow 2).intervalIntegrable _ _)]
    _ ≤ ‖f‖*‖g‖*((C₁*‖u‖^2+C₂*‖v‖^2)/2) := by
        gcongr
        · exact h1 u
        · exact h2 v
    _ = (C₁+C₂)/2*‖f‖*‖g‖ := by rw [nu,nv]; ring

end SlabHeat3D.FiniteMin

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y
variable (s : Fin 3 → Fin j) (hs : Injective s) (sJ : Fin 3 → Fin j)
  {ι : Type*} [Fintype ι] {Λ : Type*} [Fintype Λ] {I : Type*} [Fintype I] (a : I → J → ℝ) (A : Matrix J J ℝ) (ε : ℝ)

/-! ### (iv) from (i) and the adjoint form of (iii) -/

theorem normSq_toLp {α : Type*} [Fintype α] (F : α → Ten J j) :
    ‖(WithLp.toLp 2 F : PiLp 2 (fun _ : α => Ten J j))‖^2=∑ x,‖F x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]

theorem u3_cont (A : Matrix J J ℝ) (K : Ten J j) : Continuous fun t => u3 s (flowMat A t) K := by
  have eu : ∀ t,u3 s (flowMat A t) K=NormedSpace.exp (t • legOp A (s 0))
      (NormedSpace.exp (t • legOp A (s 1)) (NormedSpace.exp (t • legOp A (s 2)) K)) := by
    intro t; rw [exp_legOp,exp_legOp,exp_legOp]; rfl
  simp_rw [eu]
  exact (exp_cont _).clm_apply ((exp_cont _).clm_apply ((exp_cont _).clm_apply continuous_const))

/-- **le:gr-read (iv)**: `A(t)=D_IU_I(t)^{⊗3}` on the input, square integrable by (i)
(`hi`), `B(t)^*=E_J^*V_{j-3}(t)^*` on the test side, square integrable by the
adjoint form of (iii) (`hadj`), paired by Cauchy–Schwarz in time. -/
theorem gr_read_four (hsJ : Injective sJ) (hdis : ∀ k,sJ k ∉ Set.range s) (d : J) (c : Fin 3 → ι → J → ℝ)
    (e : Fin 3 → Λ → J → ℝ) {h C₁ C₂ : ℝ} (hh : 0 ≤ h) (w : ℝ → ℝ) (hw : Continuous w)
    (hw1 : ∀ t ∈ Set.Icc 0 h,|w t| ≤ 1)
    (hi : ∀ K : Ten J j,∫ t in (0)..h,‖readL s hs c (u3 s (flowMat A t) K)‖^2 ≤ C₁*‖K‖^2)
    (hadj : ∀ G : Ten J j,∫ t in (0)..h,
      ‖readL sJ hsJ e (NormedSpace.exp (t • tOpLS a (restSet s) (offPairs s) A ε) G)‖^2 ≤ C₂*‖G‖^2)
    (f : PiLp 2 (fun _ : Λ => Ten J j)) (g : EuclideanSpace ℝ (ι × (Rest s → J))) :
    ∫ t in (0)..h,|w t*⟪g, readL s hs c (NormedSpace.exp (t • bI s a A ε) (insJ sJ d e f.ofLp))⟫| ≤
      (C₁+C₂)/2*‖f‖*‖g‖ := by
  set B := tOpLS a (restSet s) (offPairs s) A ε
  let P : ℝ → PiLp 2 (fun _ : Λ => Ten J j) → PiLp 2 (fun _ : ι × Λ => Ten J j) :=
    fun t x => WithLp.toLp 2 fun il => qRead s d c il.1 (u3 s (flowMat A t) (x.ofLp il.2))
  let T : ℝ → EuclideanSpace ℝ (ι × (Rest s → J)) → PiLp 2 (fun _ : ι × Λ => Ten J j) :=
    fun t y => WithLp.toLp 2 fun il => qRead sJ d e il.2 (NormedSpace.exp (t • B) (liftG s hs d y il.1))
  have hPs : ∀ t (r : ℝ) x,P t (r • x)=r • P t x := by
    intro t r x; ext il
    simp only [P,u3,PiLp.toLp_apply,PiLp.smul_apply,WithLp.ofLp_smul,Pi.smul_apply,map_smul]
  have hTs : ∀ t (r : ℝ) y,T t (r • y)=r • T t y := by
    intro t r y; ext il; simp only [T,PiLp.toLp_apply,PiLp.smul_apply,liftG_smul,map_smul]
  have hP : ∀ x,Continuous fun t => P t x := by
    intro x
    have hc : Continuous fun t => (fun il : ι × Λ => qRead s d c il.1 (u3 s (flowMat A t) (x.ofLp il.2))) :=
      continuous_pi fun il => (qRead s d c il.1).continuous.comp (u3_cont s A _)
    exact continuous_induced_rng.2 hc
  have hT : ∀ y,Continuous fun t => T t y := by
    intro y
    have hc : Continuous fun t => (fun il : ι × Λ => qRead sJ d e il.2 (NormedSpace.exp (t • B) (liftG s hs d y il.1))) :=
      continuous_pi fun il => (qRead sJ d e il.2).continuous.comp ((exp_cont B).clm_apply continuous_const)
    exact continuous_induced_rng.2 hc
  have h1 : ∀ x,∫ t in (0)..h,‖P t x‖^2 ≤ C₁*‖x‖^2 := by
    intro x
    have ex : ∀ t,‖P t x‖^2=∑ l,‖readL s hs c (u3 s (flowMat A t) (x.ofLp l))‖^2 := by
      intro t
      change ‖(WithLp.toLp 2 fun il : ι × Λ => qRead s d c il.1 (u3 s (flowMat A t) (x.ofLp il.2)) :
        PiLp 2 (fun _ : ι × Λ => Ten J j))‖^2=_
      rw [normSq_toLp,Fintype.sum_prod_type,sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [norm_readL_sq,← sum_norm_qRead s hs d c]
    have ci : ∀ l,IntervalIntegrable (fun t => ‖readL s hs c (u3 s (flowMat A t) (x.ofLp l))‖^2)
        MeasureTheory.volume 0 h := fun l =>
      (((readL s hs c).continuous.comp (u3_cont s A _)).norm.pow 2).intervalIntegrable _ _
    calc ∫ t in (0)..h,‖P t x‖^2
        = ∫ t in (0)..h,∑ l,‖readL s hs c (u3 s (flowMat A t) (x.ofLp l))‖^2 :=
          intervalIntegral.integral_congr fun t _ => ex t
      _ = ∑ l,∫ t in (0)..h,‖readL s hs c (u3 s (flowMat A t) (x.ofLp l))‖^2 :=
          intervalIntegral.integral_finset_sum fun l _ => ci l
      _ ≤ ∑ l,C₁*‖x.ofLp l‖^2 := sum_le_sum fun l _ => hi _
      _ = C₁*‖x‖^2 := by rw [← mul_sum,PiLp.norm_sq_eq_of_L2]
  have h2 : ∀ y,∫ t in (0)..h,‖T t y‖^2 ≤ C₂*‖y‖^2 := by
    intro y
    have ey : ∀ t,‖T t y‖^2=∑ i,‖readL sJ hsJ e (NormedSpace.exp (t • B) (liftG s hs d y i))‖^2 := by
      intro t
      change ‖(WithLp.toLp 2 fun il : ι × Λ => qRead sJ d e il.2 (NormedSpace.exp (t • B) (liftG s hs d y il.1)) :
        PiLp 2 (fun _ : ι × Λ => Ten J j))‖^2=_
      rw [normSq_toLp,Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [norm_readL_sq,← sum_norm_qRead sJ hsJ d e]
    have ci : ∀ i,IntervalIntegrable (fun t => ‖readL sJ hsJ e (NormedSpace.exp (t • B) (liftG s hs d y i))‖^2)
        MeasureTheory.volume 0 h := fun i =>
      (((readL sJ hsJ e).continuous.comp ((exp_cont B).clm_apply continuous_const)).norm.pow 2).intervalIntegrable _ _
    calc ∫ t in (0)..h,‖T t y‖^2
        = ∫ t in (0)..h,∑ i,‖readL sJ hsJ e (NormedSpace.exp (t • B) (liftG s hs d y i))‖^2 :=
          intervalIntegral.integral_congr fun t _ => ey t
      _ = ∑ i,∫ t in (0)..h,‖readL sJ hsJ e (NormedSpace.exp (t • B) (liftG s hs d y i))‖^2 :=
          intervalIntegral.integral_finset_sum fun i _ => ci i
      _ ≤ ∑ i,C₂*‖liftG s hs d y i‖^2 := sum_le_sum fun i _ => hadj _
      _ = C₂*‖y‖^2 := by rw [← mul_sum,norm_liftG]
  have key := FiniteMin.time_pairing2 P T hPs hTs hP hT w hw hh hw1 h1 h2 f g
  refine le_of_eq_of_le (intervalIntegral.integral_congr fun t _ => ?_) key
  have ei : ⟪T t g, P t f⟫=∑ i,∑ l,⟪qRead sJ d e l (NormedSpace.exp (t • B) (liftG s hs d g i)),
      qRead s d c i (u3 s (flowMat A t) (f.ofLp l))⟫ := by
    rw [PiLp.inner_apply,Fintype.sum_prod_type]
  change |w t*_|=|w t*⟪T t g, P t f⟫|
  rw [ei,pair_iv s hs sJ a A ε hdis d c e t f.ofLp g]

end SlabHeat3D.Tensor
