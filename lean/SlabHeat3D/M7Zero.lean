import SlabHeat3D.M7Parity
import SlabHeat3D.M6Closure

/-! # M7, R27 (256) at `α=0` and the continuity of `G_ℓ` at zero width

At zero width the functional (256) is
`𝒟_0(E)=ℓ(⟨E,𝔄E⟩+⟨G,A_-^{-1}G⟩)+∫w(E_L-½)²+∫w(E_R+½)²`, `G=ℓ^{-1}vD`.
Since `G` is odd (`GraphState.grad_odd`), `A_-^{-1}G=C_0^{-1}G`
(`odd_resolvent_inverts`), and for `α>0` the M6 functional uses
`B_αG=C_α^{-1}G` (`odd_resolvent_eq`). Thus
`𝒟_α(E)-𝒟_0(E)=ℓα‖E‖²+ℓ(⟨G,C_α^{-1}G⟩-⟨G,C_0^{-1}G⟩)`, and the last
bracket is at most `α‖G‖²/m²`. Near minimizers have `‖G‖²` bounded
uniformly in `α`, because `𝒟_α≥ℓ⟨G,C_α^{-1}G⟩≥ℓ‖G‖²/(‖𝔄‖+α+1)`. Hence
`G_ℓ(0)≤G_ℓ(α)+Cα` and `limsup G_ℓ(α)≤G_ℓ(0)`: `G_ℓ` is continuous at `0`
(R27 §3: subtract the two variational equations).
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real Topology InnerProductSpace
noncomputable section

local notation "μ" => cellLaw.prod waveLaw
local notation "HR" => Lp ℝ 2 (cellLaw.prod waveLaw)

variable {ν : ℝ} (p : 0<ν)

/-- **R27 (256) at `α=0`**, with `B_0=A_-^{-1}` acting on the odd `G`. -/
def zeroForm (ℓ : ℝ) (E : GraphState ν) : ℝ :=
  ℓ*(⟪E.vec,realCollision p E.vec⟫_ℝ+⟪E.grad ℓ,oddResolvent p 0 (E.grad ℓ)⟫_ℝ)+
    (∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw)+
    ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw

/-- **`G_ℓ(0)=min𝒟_0`**, the slab conductance `𝒢` of (primal). -/
def zeroWidth (ℓ : ℝ) : ℝ := ⨅ E : GraphState ν, zeroForm p ℓ E

/-- The zero-width form really uses `A_-^{-1}`: `C_0^{-1}G` is odd and `𝔄C_0^{-1}G=G`. -/
theorem zero_form_inverse (ℓ : ℝ) (E : GraphState ν) :
    normalPullR (oddResolvent p 0 (E.grad ℓ))=-oddResolvent p 0 (E.grad ℓ) ∧
      realCollision p (oddResolvent p 0 (E.grad ℓ))=E.grad ℓ :=
  odd_resolvent_inverts p (E.grad_odd ℓ)

include p in
theorem face_nonneg (a : SlabWave → ℝ) (s : ℝ) : 0 ≤ ∫ k, slabWeight ν k*(a k-s)^2 ∂waveLaw :=
  integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)

theorem zero_form_nonneg {ℓ : ℝ} (hl : 0<ℓ) (E : GraphState ν) : 0 ≤ zeroForm p ℓ E := by
  unfold zeroForm
  have h1 := real_collision_nonneg p E.vec
  have h2 := odd_resolvent_nonneg p le_rfl (E.grad ℓ)
  have h3 : 0 ≤ ∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw :=
    integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)
  have h4 : 0 ≤ ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw :=
    integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)
  positivity

/-- `𝒟_α` with `B_α=C_α^{-1}`. -/
theorem primal_form_odd {ℓ α : ℝ} (hα : 0<α) (E : GraphState ν) :
    primalForm p ℓ hα E=ℓ*(⟪E.vec,realCollision p E.vec⟫_ℝ+α*‖E.vec‖^2+
      ⟪E.grad ℓ,oddResolvent p α (E.grad ℓ)⟫_ℝ)+
      (∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw)+
      ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw := by
  unfold primalForm
  rw [odd_resolvent_eq p hα (E.grad_odd ℓ), shifted_inner]

/-- **`𝒟_α-𝒟_0=ℓα‖E‖²+ℓ(⟨G,C_α^{-1}G⟩-⟨G,C_0^{-1}G⟩)`.** -/
theorem primal_zero_sub {ℓ α : ℝ} (hα : 0<α) (E : GraphState ν) :
    primalForm p ℓ hα E-zeroForm p ℓ E=ℓ*α*‖E.vec‖^2+
      ℓ*(⟪E.grad ℓ,oddResolvent p α (E.grad ℓ)⟫_ℝ-⟪E.grad ℓ,oddResolvent p 0 (E.grad ℓ)⟫_ℝ) := by
  rw [primal_form_odd]; unfold zeroForm; ring

theorem primal_form_lower {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) (E : GraphState ν) :
    ℓ*‖E.grad ℓ‖^2 ≤ (‖realCollision p‖+α+1)*primalForm p ℓ hα E := by
  rw [primal_form_odd]
  have c := odd_resolvent_coercive p hα.le (E.grad ℓ)
  have h1 := real_collision_nonneg p E.vec
  have h3 : 0 ≤ ∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw :=
    integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)
  have h4 : 0 ≤ ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw :=
    integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)
  have hA : 0<‖realCollision p‖+α+1 := by positivity
  have k : ℓ*⟪E.grad ℓ,oddResolvent p α (E.grad ℓ)⟫_ℝ ≤ ℓ*(⟪E.vec,realCollision p E.vec⟫_ℝ+
      α*‖E.vec‖^2+⟪E.grad ℓ,oddResolvent p α (E.grad ℓ)⟫_ℝ)+
      (∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw)+
      ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw := by
    nlinarith [mul_nonneg hl.le h1, mul_nonneg hl.le (mul_nonneg hα.le (sq_nonneg ‖E.vec‖))]
  calc ℓ*‖E.grad ℓ‖^2 ≤ ℓ*((‖realCollision p‖+α+1)*⟪E.grad ℓ,oddResolvent p α (E.grad ℓ)⟫_ℝ) :=
        mul_le_mul_of_nonneg_left c hl.le
    _ = (‖realCollision p‖+α+1)*(ℓ*⟪E.grad ℓ,oddResolvent p α (E.grad ℓ)⟫_ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k hA.le

theorem primal_form_nonneg {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) (E : GraphState ν) :
    0 ≤ primalForm p ℓ hα E := by
  rw [primal_form_odd]
  have h1 := real_collision_nonneg p E.vec
  have h2 := odd_resolvent_nonneg p hα.le (E.grad ℓ)
  have h3 : 0 ≤ ∫ k, slabWeight ν k*(E.left k-1/2)^2 ∂waveLaw :=
    integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)
  have h4 : 0 ≤ ∫ k, slabWeight ν k*(E.right k+1/2)^2 ∂waveLaw :=
    integral_nonneg fun k => mul_nonneg (slab_weight_nonneg p k) (sq_nonneg _)
  positivity

theorem zero_vec : (GraphState.zero : GraphState ν).vec=0 := by
  apply Lp.ext
  filter_upwards [(GraphState.zero : GraphState ν).e_mem.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with x a b
  change (GraphState.zero : GraphState ν).e_mem.toLp _ x=_
  rw [a, b]; rfl

theorem zero_grad (ℓ : ℝ) : (GraphState.zero : GraphState ν).grad ℓ=0 := by
  change ℓ⁻¹ • (GraphState.zero : GraphState ν).vd_mem.toLp _=0
  have : (GraphState.zero : GraphState ν).vd_mem.toLp _=0 := by
    apply Lp.ext
    filter_upwards [(GraphState.zero : GraphState ν).vd_mem.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ]
      with x a b
    rw [a, b]; change normalVelocity ν x.2*0=0; ring
  rw [this, smul_zero]

/-- The zero state has the same value at every width. -/
theorem primal_form_zero {ℓ α : ℝ} (hα : 0<α) :
    primalForm p ℓ hα (GraphState.zero : GraphState ν)=zeroForm p ℓ GraphState.zero := by
  have := primal_zero_sub p (ℓ:=ℓ) hα (GraphState.zero : GraphState ν)
  rw [zero_vec, zero_grad] at this
  simp only [norm_zero, map_zero, inner_zero_left] at this
  linarith

theorem zero_width_le {ℓ : ℝ} (hl : 0<ℓ) (E : GraphState ν) : zeroWidth p ℓ ≤ zeroForm p ℓ E :=
  ciInf_le ⟨0, by rintro _ ⟨F, rfl⟩; exact zero_form_nonneg p hl F⟩ E

theorem primal_width_le {ℓ α : ℝ} (hl : 0<ℓ) (hα : 0<α) (E : GraphState ν) :
    primalWidth p ℓ hα ≤ primalForm p ℓ hα E := by
  refine ciInf_le ⟨primalValue p ℓ α, ?_⟩ E
  rintro _ ⟨F, rfl⟩
  show primalValue p ℓ α ≤ primalForm p ℓ hα F
  obtain ⟨u, umem, uval, umin⟩ := closure_minimum p hl hα
  rw [primal_form_embed p hl hα, ← uval]
  exact umin _ (Submodule.le_topologicalClosure _ ⟨F, rfl⟩)

/-- **Lower half of the continuity:** `G_ℓ(0)≤G_ℓ(α)+Cα` for `0<α≤1`. -/
theorem zero_width_le_primal {ℓ : ℝ} (hl : 0<ℓ) : ∃ C, ∀ α (hα : 0<α), α ≤ 1 →
    zeroWidth p ℓ ≤ primalWidth p ℓ hα+C*α := by
  obtain ⟨m,m0,hm⟩ := odd_resolvent_close p
  set W := zeroForm p ℓ (GraphState.zero : GraphState ν)
  refine ⟨(‖realCollision p‖+2)*(W+1)/m^2, fun α hα h1 => ?_⟩
  have hW : primalWidth p ℓ hα ≤ W := (primal_width_le p hl hα _).trans_eq (primal_form_zero p hα)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  haveI : Nonempty (GraphState ν) := ⟨GraphState.zero⟩
  obtain ⟨E, hE⟩ := exists_lt_of_ciInf_lt (f:=fun E : GraphState ν => primalForm p ℓ hα E)
    (show primalWidth p ℓ hα<primalWidth p ℓ hα+min ε 1 by linarith)
  have hEW : primalForm p ℓ hα E ≤ W+1 := by linarith [min_le_right ε 1]
  have low := primal_form_lower p hl hα E
  have hP : 0 ≤ primalForm p ℓ hα E := primal_form_nonneg p hl hα E
  have hG : ℓ*‖E.grad ℓ‖^2 ≤ (‖realCollision p‖+2)*(W+1) := by
    have a1 : (‖realCollision p‖+α+1)*primalForm p ℓ hα E ≤ (‖realCollision p‖+2)*primalForm p ℓ hα E :=
      mul_le_mul_of_nonneg_right (by linarith) hP
    have a2 : (‖realCollision p‖+2)*primalForm p ℓ hα E ≤ (‖realCollision p‖+2)*(W+1) :=
      mul_le_mul_of_nonneg_left hEW (by positivity)
    linarith
  have d := primal_zero_sub p (ℓ:=ℓ) hα E
  have cl := hm α hα.le (E.grad ℓ)
  have key : zeroForm p ℓ E ≤ primalForm p ℓ hα E+ℓ*(α*‖E.grad ℓ‖^2/m^2) := by
    have e1 := (abs_le.1 cl).1
    have : 0 ≤ ℓ*α*‖E.vec‖^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 cl).2 hl.le]
  have last : ℓ*(α*‖E.grad ℓ‖^2/m^2) ≤ (‖realCollision p‖+2)*(W+1)/m^2*α := by
    rw [show ℓ*(α*‖E.grad ℓ‖^2/m^2)=α*(ℓ*‖E.grad ℓ‖^2)/m^2 by ring, div_mul_eq_mul_div,
      mul_comm ((‖realCollision p‖+2)*(W+1)) α]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG hα.le) (by positivity)
  calc zeroWidth p ℓ ≤ zeroForm p ℓ E := zero_width_le p hl E
    _ < primalWidth p ℓ hα+min ε 1+(‖realCollision p‖+2)*(W+1)/m^2*α := by linarith
    _ ≤ _ := by linarith [min_le_left ε 1]

/-- **Upper half of the continuity:** for every `ε>0`, eventually `G_ℓ(α)<G_ℓ(0)+ε`. -/
theorem primal_lt_zero_width {ℓ : ℝ} (hl : 0<ℓ) {ε : ℝ} (hε : 0<ε) :
    ∃ η>0, ∀ α (hα : 0<α), α<η → primalWidth p ℓ hα<zeroWidth p ℓ+ε := by
  haveI : Nonempty (GraphState ν) := ⟨GraphState.zero⟩
  obtain ⟨E, hE⟩ := exists_lt_of_ciInf_lt (f:=fun E : GraphState ν => zeroForm p ℓ E)
    (show zeroWidth p ℓ<zeroWidth p ℓ+ε/2 by linarith)
  obtain ⟨m,m0,hm⟩ := odd_resolvent_close p
  set Q := ℓ*‖E.vec‖^2+ℓ*‖E.grad ℓ‖^2/m^2
  have hQ : 0 ≤ Q := by positivity
  refine ⟨ε/2/(Q+1), by positivity, fun α hα hη => ?_⟩
  have d := primal_zero_sub p (ℓ:=ℓ) hα E
  have cl := hm α hα.le (E.grad ℓ)
  have up : primalForm p ℓ hα E ≤ zeroForm p ℓ E+α*Q := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 cl).1 hl.le
    have e : α*Q=ℓ*α*‖E.vec‖^2+ℓ*(α*‖E.grad ℓ‖^2/m^2) := by simp only [Q]; ring
    nlinarith
  have aQ : α*Q<ε/2 := by
    have : α*(Q+1)<ε/2 := by rwa [lt_div_iff₀ (by positivity)] at hη
    nlinarith
  calc primalWidth p ℓ hα ≤ primalForm p ℓ hα E := primal_width_le p hl hα E
    _ < _ := by linarith

/-- `G_ℓ` as a function on `[0,∞)`: `G_ℓ(α)=min𝒟_α`. -/
def slabWidth (ℓ α : ℝ) : ℝ := if h : 0<α then primalWidth p ℓ h else zeroWidth p ℓ

/-- **`G_ℓ` is continuous at `α=0`:** `G_ℓ(α)→G_ℓ(0)` as `α↓0`. -/
theorem slab_width_continuous {ℓ : ℝ} (hl : 0<ℓ) :
    Tendsto (slabWidth p ℓ) (𝓝[>] 0) (𝓝 (zeroWidth p ℓ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := zero_width_le_primal p hl
  obtain ⟨η, η0, hη⟩ := primal_lt_zero_width p hl hε
  set C' := |C|+1
  refine ⟨min (min η 1) (ε/2/C'), by positivity, fun α hα hd => ?_⟩
  have hα0 : 0<α := hα
  rw [Real.dist_eq, sub_zero, abs_of_pos hα0] at hd
  have h1 : α<η := hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : α ≤ 1 := (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have h3 : α<ε/2/C' := hd.trans_le (min_le_right _ _)
  simp only [slabWidth, dif_pos hα0, Real.dist_eq]
  have up := hη α hα0 h1
  have lo := hC α hα0 h2
  have hC' : 0<C' := by positivity
  have : C*α<ε/2 := by
    have : α*C'<ε/2 := by rwa [lt_div_iff₀ hC'] at h3
    nlinarith [le_abs_self C]
  rw [abs_lt]; constructor <;> linarith

end
end SlabHeat3D
