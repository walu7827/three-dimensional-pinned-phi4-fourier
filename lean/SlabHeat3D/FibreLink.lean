import SlabHeat3D.FibreSum

/-! # M3, Lemma le:return-positive: from the fibres to the return form

`fibre_sum` bounds the summed fibre compressions for arbitrary fibre
functions. Here it is applied to the fibres `f_p(k)=pol Y k (p-k)` of a
symmetric coefficient matrix `Y`. The bare return is bounded uniformly on
bounded time intervals, so the same-polarization part, which vanishes by
Lemma le:fibre, may be dropped. Transverse translation invariance puts all
fibres at total momentum `(p₁,0,0)`. The norm identity and the mismatch bound
of Lemma le:fibre normalize the error terms. -/

namespace SlabHeat3D.EulerSum
open MeasureTheory Set Filter Finset Matrix
open scoped Real Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

section bound
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The return output at a fixed time is bounded in Hilbert–Schmidt norm by
the operator norms of the reading rows and of the propagator. -/
theorem ret_out_hs {c : ℝ} (F T : Matrix ι κ ℝ) (E Y : Matrix κ κ ℝ) (hF : ‖F‖ ≤ c) (hT : ‖T‖ ≤ c)
    (hE : ‖E‖ ≤ c) : hsN (retOut F T E Y) ≤ 96*c^12*hsN Y := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans hF
  have hZ : ‖posZ F E‖ ≤ c^3 := by
    unfold posZ
    calc ‖F*E*Fᵀ‖ ≤ ‖F*E‖*‖Fᵀ‖ := l2_opNorm_mul _ _
      _ ≤ (‖F‖*‖E‖)*‖F‖ := by
          rw [transpose_norm192]; exact mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (c*c)*c := mul_le_mul (mul_le_mul hF hE (norm_nonneg _) c0) hF (norm_nonneg _) (by positivity)
      _ = c^3 := by ring
  unfold retOut
  generalize posZ F E = Z at hZ
  have Z2 : ‖Z ⊙ Z‖ ≤ c^6 := (had_norm205 _ _).trans (by
    calc ‖Z‖*‖Z‖ ≤ c^3*c^3 := mul_le_mul hZ hZ (norm_nonneg _) (pow_nonneg c0 3)
      _ = c^6 := by ring)
  have Z3 : ‖Z ⊙ Z ⊙ Z‖ ≤ c^9 := (had_norm205 _ _).trans (by
    calc ‖Z ⊙ Z‖*‖Z‖ ≤ c^6*c^3 := mul_le_mul Z2 hZ (norm_nonneg _) (pow_nonneg c0 6)
      _ = c^9 := by ring)
  have hG : ‖(Tᵀ*(Z ⊙ Z ⊙ Z)*T)ᵀ‖ ≤ c^11 := by
    rw [transpose_norm192]
    calc ‖Tᵀ*(Z ⊙ Z ⊙ Z)*T‖ ≤ ‖Tᵀ*(Z ⊙ Z ⊙ Z)‖*‖T‖ := l2_opNorm_mul _ _
      _ ≤ (‖Tᵀ‖*‖Z ⊙ Z ⊙ Z‖)*‖T‖ := mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (c*c^9)*c := by
          rw [transpose_norm192]
          exact mul_le_mul (mul_le_mul hT Z3 (norm_nonneg _) c0) hT (norm_nonneg _)
            (mul_nonneg c0 (pow_nonneg c0 9))
      _ = c^11 := by ring
  have t1 : hsN ((24:ℝ) • (E*Y*(Tᵀ*(Z ⊙ Z ⊙ Z)*T)ᵀ)) ≤ 24*c^12*hsN Y := by
    rw [hsN_smul,abs_of_pos (by norm_num : (0:ℝ)<24)]
    calc 24*hsN (E*Y*(Tᵀ*(Z ⊙ Z ⊙ Z)*T)ᵀ) ≤ 24*((‖E‖*hsN Y)*c^11) := by
          refine mul_le_mul_of_nonneg_left ((hsN_mul_right _ _).trans ?_) (by norm_num)
          exact mul_le_mul (hsN_mul_left _ _) hG (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hsN_nonneg _))
      _ ≤ 24*((c*hsN Y)*c^11) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg c0 11)) (by norm_num)
          exact mul_le_mul_of_nonneg_right hE (hsN_nonneg _)
      _ = 24*c^12*hsN Y := by ring
  have s1 : hsN (F*E*Y*Tᵀ) ≤ c^3*hsN Y := by
    calc hsN (F*E*Y*Tᵀ) ≤ hsN (F*E*Y)*‖Tᵀ‖ := hsN_mul_right _ _
      _ ≤ (‖F*E‖*hsN Y)*‖T‖ := by
          rw [transpose_norm192]; exact mul_le_mul_of_nonneg_right (hsN_mul_left _ _) (norm_nonneg _)
      _ ≤ ((c*c)*hsN Y)*c := mul_le_mul (mul_le_mul_of_nonneg_right
          ((l2_opNorm_mul _ _).trans (mul_le_mul hF hE (norm_nonneg _) c0)) (hsN_nonneg _)) hT
          (norm_nonneg _) (mul_nonneg (mul_nonneg c0 c0) (hsN_nonneg _))
      _ = c^3*hsN Y := by ring
  have s2 : hsN ((Z ⊙ Z) ⊙ (F*E*Y*Tᵀ)) ≤ c^9*hsN Y := (hsN_had_norm _ _).trans (by
    calc ‖Z ⊙ Z‖*hsN (F*E*Y*Tᵀ) ≤ c^6*(c^3*hsN Y) := mul_le_mul Z2 s1 (hsN_nonneg _) (pow_nonneg c0 6)
      _ = c^9*hsN Y := by ring)
  have t2 : hsN ((72:ℝ) • (E*Fᵀ*((Z ⊙ Z) ⊙ (F*E*Y*Tᵀ))ᵀ*T)) ≤ 72*c^12*hsN Y := by
    rw [hsN_smul,abs_of_pos (by norm_num : (0:ℝ)<72)]
    have s3 : hsN (E*Fᵀ*((Z ⊙ Z) ⊙ (F*E*Y*Tᵀ))ᵀ*T) ≤ c^12*hsN Y := by
      calc _ ≤ hsN (E*Fᵀ*((Z ⊙ Z) ⊙ (F*E*Y*Tᵀ))ᵀ)*‖T‖ := hsN_mul_right _ _
        _ ≤ (‖E*Fᵀ‖*hsN ((Z ⊙ Z) ⊙ (F*E*Y*Tᵀ))ᵀ)*‖T‖ :=
            mul_le_mul_of_nonneg_right (hsN_mul_left _ _) (norm_nonneg _)
        _ ≤ ((c*c)*(c^9*hsN Y))*c := by
            rw [hsN_tr]
            refine mul_le_mul (mul_le_mul ((l2_opNorm_mul _ _).trans ?_) s2 (hsN_nonneg _)
              (mul_nonneg c0 c0)) hT (norm_nonneg _)
              (mul_nonneg (mul_nonneg c0 c0) (mul_nonneg (pow_nonneg c0 9) (hsN_nonneg _)))
            rw [transpose_norm192]; exact mul_le_mul hE hF (norm_nonneg _) c0
        _ = c^12*hsN Y := by ring
    linarith
  calc _ ≤ _ := hsN_add _ _
    _ ≤ 24*c^12*hsN Y+72*c^12*hsN Y := add_le_add t1 t2
    _ = 96*c^12*hsN Y := by ring

end bound

/-- **The bare return is bounded** uniformly in the board on a bounded time
interval: `|bareForm ν t X Y| ≤ K‖X‖‖Y‖` for `t∈[0,R]`. -/
theorem bare_form_le {ν : ℝ} (hν : 0<ν) (R : ℝ) :
    ∃ K ≥ (0:ℝ),∀ (n M : ℕ) [NeZero M],∀ t ∈ Icc (0:ℝ) R,
      ∀ X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,|bareForm ν t X Y| ≤ K*hsN X*hsN Y := by
  obtain ⟨C₁,C₁0,h₁⟩ := (reading205 (ν:=ν) (R:=R) hν false).bound
  obtain ⟨C₂,C₂0,h₂⟩ := (reading205 (ν:=ν) (R:=R) hν true).bound
  obtain ⟨C₃,C₃0,h₃⟩ := (flow_approx205 (ν:=ν) (R:=R)).bound
  have at0 := (Filter.eventually_comap.1 (h₁.and (h₂.and h₃))).self_of_nhds
  set c := max C₁ (max C₂ C₃)
  refine ⟨96*c^12,by positivity,fun n M _ t ht X Y => ?_⟩
  obtain ⟨⟨-,b₁⟩,⟨-,b₂⟩,⟨-,b₃⟩⟩ :=
    at0 ⟨n,M,inferInstance,0,hν,le_rfl,by rw [mul_zero]; exact pow_pos hν 4,t,ht⟩ rfl
  dsimp only at b₁ b₂ b₃
  rw [← rotation205 hν] at b₃
  rw [bareForm,ret_form_out]
  calc |hsIn X _| ≤ hsN X*hsN (retOut _ _ _ Y) := hsIn_le _ _
    _ ≤ hsN X*(96*c^12*hsN Y) := mul_le_mul_of_nonneg_left (ret_out_hs _ _ _ _
        (b₁.trans (le_max_left _ _)) (b₂.trans ((le_max_left _ _).trans (le_max_right _ _)))
        (b₃.trans ((le_max_right _ _).trans (le_max_right _ _)))) (hsN_nonneg _)
    _ = 96*c^12*hsN X*hsN Y := by ring

section fibres
variable {n M : ℕ} [NeZero M]

/-- Transverse translation of a phase coordinate. -/
def shiftC (a : Face M) : SlabCoord (Site n M) → SlabCoord (Site n M) :=
  Sum.map (fun s => s+(0,a)) (fun s => s+(0,a))

/-- **Transverse translation invariance forces total momentum `(p₁,0,0)`.** -/
theorem fib_off {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (inv : ∀ (a : Face M) (x y : SlabCoord (Site n M)),Y (shiftC a x) (shiftC a y)=Y x y)
    {p : SlabGrid n M} (hp : p.2 ≠ 0) : fib Y p=fun _ => 0 := by
  funext k
  have e : k.2+(p-k).2=p.2 := by rw [Prod.snd_sub]; abel
  simp only [fib,pol,mhat]
  refine grid_transform2_momentum (fun a x y => ?_) (by rw [e]; exact hp)
  have i1 := inv a (Sum.inl x) (Sum.inl y)
  have i2 := inv a (Sum.inr x) (Sum.inr y)
  have i3 := inv a (Sum.inl x) (Sum.inr y)
  have i4 := inv a (Sum.inr x) (Sum.inl y)
  simp only [shiftC,Sum.map_inl,Sum.map_inr] at i1 i2 i3 i4
  simp only [joinC,symPart,rotPart,Matrix.of_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.toBlocks₁₁,Matrix.toBlocks₂₂,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,i1,i2,i3,i4]

/-- **The norm identity** in the normalization of the cells:
`∑_p‖f_p‖²=V/2‖Y°‖²`. -/
theorem fib_energy (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    ∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (fib Y p)‖^2=slabVolume n M/2*hsN (oppPart Y)^2 := by
  have V0 := slab_volume_pos (n:=n) (M:=M)
  simp only [cellLp_norm_sq]
  rw [← mul_sum]
  have e : ∑ p : SlabGrid n M,∑ j,‖fib Y p j‖^2=∑ k,∑ q,‖pol Y k q‖^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => (Equiv.subRight k).sum_comp (fun q => ‖pol Y k q‖^2)
  rw [e,pol_energy,← vol_eq]
  field_simp

/-- **The mismatch bound** in the normalization of the cells:
`∑_p‖(Ω(k)-Ω(p-k))f_p‖²≤V/2‖(J₁+J₂)Y‖²`. -/
theorem fib_mismatch {ν : ℝ} (hν : 0<ν) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    ∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M)
      (fun k => ((gridFreq ν k-gridFreq ν (p-k):ℝ):ℂ)*fib Y p k)‖^2 ≤
      slabVolume n M/2*hsN ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)^2 := by
  have V0 := slab_volume_pos (n:=n) (M:=M)
  simp only [cellLp_norm_sq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  rw [← mul_sum]
  have e : ∑ p : SlabGrid n M,∑ j,|gridFreq ν j-gridFreq ν (p-j)|^2*‖fib Y p j‖^2=
      ∑ k,∑ q,|gridFreq ν k-gridFreq ν q|^2*‖pol Y k q‖^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ =>
      (Equiv.subRight k).sum_comp (fun q => |gridFreq ν k-gridFreq ν q|^2*‖pol Y k q‖^2)
  rw [e,← vol_eq]
  calc (slabVolume n M)⁻¹*∑ k,∑ q,|gridFreq ν k-gridFreq ν q|^2*‖pol Y k q‖^2 ≤
        (slabVolume n M)⁻¹*(slabVolume n M^2/2*hsN ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)^2) :=
      mul_le_mul_of_nonneg_left (pol_mismatch hν Y) (inv_nonneg.2 V0.le)
    _ = _ := by field_simp

end fibres

section forms
variable {n M : ℕ} [NeZero M] {ν : ℝ}

theorem bare_form_sub_left (t : ℝ) (X X' Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    bareForm ν t (X-X') Y=bareForm ν t X Y-bareForm ν t X' Y := by
  simp only [bareForm,ret_form_out]
  rw [hsIn_comm (X-X'),hsIn_sub,hsIn_comm _ X,hsIn_comm _ X']

theorem bare_form_sub_right (t : ℝ) (X Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    bareForm ν t X (Y-Y')=bareForm ν t X Y-bareForm ν t X Y' := by
  simp only [bareForm]
  rw [ret_form_swap,ret_form_swap _ _ _ X Y,ret_form_swap _ _ _ X Y',ret_form_out,ret_form_out,ret_form_out,
    hsIn_comm (Y-Y'),hsIn_sub,hsIn_comm _ Y,hsIn_comm _ Y']

theorem compC_t_cont (hν : 0<ν) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) :
    Continuous (fun t => compC ν t p g f) := by
  simp_rw [comp_explicit hν]
  unfold gridForm
  exact continuous_const.mul ((continuous_const.mul (continuous_finset_sum _ fun k _ =>
      continuous_const.mul ((pMul_t_cont hν p k).mul continuous_const))).add
    (continuous_const.mul (continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_const.mul
      (continuous_finset_sum _ fun k' _ => (pKer_t_cont hν p k k').mul continuous_const)))))

/-- The opposite-polarization part of the bare return integrated up to `H`
is the sum over fibres of the real parts of the fibre compressions. -/
theorem bare_int_fibres (hν : 0<ν) (H : ℝ) {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (sY : Yᵀ=Y) :
    ∫ t in (0:ℝ)..H,bareForm ν t (oppPart Y) (oppPart Y)=
      ∑ p,(∫ t in (0:ℝ)..H,compC ν t p (fib Y p) (fib Y p)).re := by
  have e1 : ((∫ t in (0:ℝ)..H,bareForm ν t (oppPart Y) (oppPart Y) : ℝ) : ℂ)=
      ∫ t in (0:ℝ)..H,((bareForm ν t (oppPart Y) (oppPart Y) : ℝ) : ℂ) := intervalIntegral.integral_ofReal.symm
  have e2 : ∫ t in (0:ℝ)..H,((bareForm ν t (oppPart Y) (oppPart Y) : ℝ) : ℂ)=
      ∫ t in (0:ℝ)..H,∑ p,compC ν t p (fib Y p) (fib Y p) :=
    intervalIntegral.integral_congr (fun t _ => bare_form_comp hν t sY sY)
  rw [intervalIntegral.integral_finset_sum (fun p _ => (compC_t_cont hν p _ _).intervalIntegrable 0 H)] at e2
  have := congrArg Complex.re (e1.trans e2)
  rwa [Complex.ofReal_re,Complex.re_sum] at this

end forms

section lower
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- **Lemma le:return-positive, the lower bound.** On an approximate null
vector, symmetric and invariant under transverse translations, the return
form controls, up to an arbitrarily small error, `δ‖(I-Π)f_p‖²` on the inner
fibres and `2λ₀‖f_p‖²` on the outer fibres, where `δ` is the gap of
Proposition pr:gap and `λ₀` a lower bound of `λ`; the inner radius may be
taken below any given `η₁`. -/
theorem return_lower {ν b A : ℝ} (hν : 0<ν) (hm : Tendsto m atTop atTop) (hA : 0≤A) (hb : 0<b)
    {δg lam : ℝ} (hδg : ∀ F : Lp ℂ 2 waveLaw,δg*‖F-(collisionNull ν hν).starProjection F‖^2 ≤
      RCLike.re ⟪bareCollisionOperator ν hν F,F⟫_ℂ)
    (hlam : ∀ x,lam ≤ loss208 ν x) {δ : ℝ} (hδ : 0<δ) {η₁ : ℝ} (hη₁ : 0<η₁) :
    ∃ η ∈ Ioc 0 η₁,∃ e>0,∃ τ>0,∀ᶠ n : ℕ in atTop,(n:ℝ) ≤ A*m n → ∀ {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ),
      ε ≤ e → hsN Y ≤ b → hsN (twoLeg (hartreeEnergyRoot n (m n) hν zero_le_one a s) Y) ≤ τ → Yᵀ=Y →
      (∀ (c : Face (m n)) (x y : SlabCoord (Site n (m n))),Y (shiftC c x) (shiftC c y)=Y x y) →
      4*(slabVolume n (m n))⁻¹*(
        (∑ p ∈ univ.filter (fun p : SlabGrid n (m n) => ‖wpt p‖<η),
          δg*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p)-
            (collisionNull ν hν).starProjection (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p))‖^2)+
        (∑ p ∈ univ.filter (fun p : SlabGrid n (m n) => η ≤ ‖wpt p‖),
          2*lam*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p)‖^2))-δ ≤
      ∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n (m n) hν zero_le_one a s) t Y Y := by
  set ε₀ := δ/(8*b^2)
  have ε00 : 0<ε₀ := by positivity
  obtain ⟨H₀,H00,hfs⟩ := fibre_sum hν hm hδg hlam ε00 hη₁
  obtain ⟨H,hH,n₀,e₁,e10,τ₁,τ10,rt⟩ :=
    ((eventually_ge_atTop H₀).and (return_truncate hν hb hA (δ:=δ/(4*b)) (by positivity))).exists
  have H0 : 0 ≤ H := H00.trans hH
  obtain ⟨K,K0,hK⟩ := bare_form_le hν H
  obtain ⟨η,hη,C,C0,ev⟩ := hfs H hH
  set X := H*K*b
  have X0 : 0 ≤ X := by positivity
  set σ := min 1 (min (δ*ν/(4*(X+1))) (δ/(8*(C+1))))
  have σ0 : 0<σ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have σ1 : σ ≤ 1 := min_le_left _ _
  have σ2 : σ ≤ δ*ν/(4*(X+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have σ3 : σ ≤ δ/(8*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨τ₂,τ20,e₂,e20,n₂,sn⟩ := spin_null hν hb σ0
  refine ⟨η,hη,min e₁ e₂,lt_min e10 e20,min τ₁ τ₂,lt_min τ10 τ20,?_⟩
  filter_upwards [ev,eventually_ge_atTop (max n₀ n₂)] with n hev hn asp ε a s Y he hY hC sY inv
  have V0 := slab_volume_pos (n:=n) (M:=m n)
  -- truncation
  have r := (rt n (m n) asp a s Y ((le_max_left _ _).trans hn) (he.trans (min_le_left _ _)) hY
    (hC.trans (min_le_left _ _)) Y).1
  have r' : δ/(4*b)*hsN Y ≤ δ/4 := by
    calc δ/(4*b)*hsN Y ≤ δ/(4*b)*b := mul_le_mul_of_nonneg_left hY (by positivity)
      _ = δ/4 := by field_simp
  -- the same-polarization part
  have sp := sn n (m n) a s Y ((le_max_right _ _).trans hn) (he.trans (min_le_right _ _)) hY
    (hC.trans (min_le_right _ _))
  have ss := same_small hν Y
  have hO : hsN (oppPart Y) ≤ b := (opp_le Y).trans hY
  have Sdef : samePart Y=Y-oppPart Y := eq_sub_of_add_eq' (opp_add_same Y)
  have pt (t : ℝ) : bareForm ν t Y Y-bareForm ν t (oppPart Y) (oppPart Y)=
      bareForm ν t (samePart Y) Y+bareForm ν t (oppPart Y) (samePart Y) := by
    rw [Sdef,bare_form_sub_left,bare_form_sub_right]; ring
  have ib : |(∫ t in (0:ℝ)..H,bareForm ν t Y Y)-∫ t in (0:ℝ)..H,bareForm ν t (oppPart Y) (oppPart Y)| ≤
      2*K*b*hsN (samePart Y)*H := by
    rw [← intervalIntegral.integral_sub ((bare_form_cont hν Y Y).intervalIntegrable 0 H)
      ((bare_form_cont hν _ _).intervalIntegrable 0 H)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=H) (C:=2*K*b*hsN (samePart Y))
      (f:=fun t => bareForm ν t Y Y-bareForm ν t (oppPart Y) (oppPart Y)) (fun t ht => by
        rw [uIoc_of_le H0] at ht
        have ht' : t ∈ Icc 0 H := ⟨ht.1.le,ht.2⟩
        simp only [Real.norm_eq_abs]
        rw [pt]
        have two : hsN Y+hsN (oppPart Y) ≤ 2*b := by linarith
        calc |bareForm ν t (samePart Y) Y+bareForm ν t (oppPart Y) (samePart Y)| ≤
              |bareForm ν t (samePart Y) Y|+|bareForm ν t (oppPart Y) (samePart Y)| := abs_add_le _ _
          _ ≤ K*hsN (samePart Y)*hsN Y+K*hsN (oppPart Y)*hsN (samePart Y) :=
              add_le_add (hK n (m n) t ht' _ _) (hK n (m n) t ht' _ _)
          _ = K*hsN (samePart Y)*(hsN Y+hsN (oppPart Y)) := by ring
          _ ≤ K*hsN (samePart Y)*(2*b) := mul_le_mul_of_nonneg_left two (mul_nonneg K0 (hsN_nonneg _))
          _ = 2*K*b*hsN (samePart Y) := by ring)
    rwa [Real.norm_eq_abs,sub_zero,abs_of_nonneg H0] at this
  have f3 : 2*K*b*hsN (samePart Y)*H ≤ δ/4 := by
    have a1 : 2*ν*(X*hsN (samePart Y)) ≤ X*σ := by
      nlinarith [mul_le_mul_of_nonneg_left (ss.trans sp.le) X0]
    have a2 : X*σ ≤ δ*ν/4 := by
      calc X*σ ≤ X*(δ*ν/(4*(X+1))) := mul_le_mul_of_nonneg_left σ2 X0
        _ ≤ δ*ν/4 := by
            rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hδ hν]
    have : 2*K*b*hsN (samePart Y)*H=2*(X*hsN (samePart Y)) := by simp only [X]; ring
    rw [this]
    nlinarith
  -- the fibres
  have hF := bare_int_fibres hν H sY
  have low := hev (fib Y) (fun p hp => fib_off inv hp)
  have E1 := fib_energy (n:=n) (M:=m n) Y
  have E2 := fib_mismatch (n:=n) (M:=m n) hν Y
  have f1 : 4*(slabVolume n (m n))⁻¹*(ε₀*∑ p,‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p)‖^2) ≤ δ/4 := by
    rw [E1]
    have q : hsN (oppPart Y)^2 ≤ b^2 := pow_le_pow_left₀ (hsN_nonneg _) hO 2
    calc 4*(slabVolume n (m n))⁻¹*(ε₀*(slabVolume n (m n)/2*hsN (oppPart Y)^2))=2*ε₀*hsN (oppPart Y)^2 := by
          field_simp; ring
      _ ≤ 2*ε₀*b^2 := mul_le_mul_of_nonneg_left q (by positivity)
      _ = δ/4 := by simp only [ε₀]; field_simp; ring
  have f2 : 4*(slabVolume n (m n))⁻¹*(C*∑ p,‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n)
      (fun k => ((gridFreq ν k-gridFreq ν (p-k):ℝ):ℂ)*fib Y p k)‖^2) ≤ δ/4 := by
    have q : hsN ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)^2 ≤ σ^2 := pow_le_pow_left₀ (hsN_nonneg _) sp.le 2
    calc _ ≤ 4*(slabVolume n (m n))⁻¹*(C*(slabVolume n (m n)/2*hsN ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left E2 C0) (by positivity)
      _ = 2*C*hsN ((bareSpin ν)ᵀ*Y+Y*bareSpin ν)^2 := by field_simp; ring
      _ ≤ 2*C*σ^2 := mul_le_mul_of_nonneg_left q (by positivity)
      _ ≤ 2*(C+1)*σ := by nlinarith [mul_le_mul_of_nonneg_left σ1 (mul_nonneg C0 σ0.le)]
      _ ≤ 2*(C+1)*(δ/(8*(C+1))) := mul_le_mul_of_nonneg_left σ3 (by positivity)
      _ = δ/4 := by field_simp; ring
  have ibl := (abs_le.1 ib).1
  have rl := (abs_le.1 r).1
  rw [hF] at ibl
  nlinarith

/-- **Lemma le:return-positive, first statement**: `liminf Re⟨u,D_n^*u⟩≥0`,
uniformly over approximate null vectors. -/
theorem return_nonneg {ν b A : ℝ} (hν : 0<ν) (hm : Tendsto m atTop atTop) (hA : 0≤A) (hb : 0<b)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ e>0,∃ τ>0,∀ᶠ n : ℕ in atTop,(n:ℝ) ≤ A*m n → ∀ {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ),
      ε ≤ e → hsN Y ≤ b → hsN (twoLeg (hartreeEnergyRoot n (m n) hν zero_le_one a s) Y) ≤ τ → Yᵀ=Y →
      (∀ (c : Face (m n)) (x y : SlabCoord (Site n (m n))),Y (shiftC c x) (shiftC c y)=Y x y) →
      -δ ≤ ∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n (m n) hν zero_le_one a s) t Y Y := by
  obtain ⟨δg,δg0,hδg⟩ := collision_gap_distance hν
  obtain ⟨x,x0,hx⟩ := minimum_loss208 hν
  obtain ⟨η,-,e,e0,τ,τ0,ev⟩ := return_lower hν hm hA hb hδg hx hδ one_pos
  refine ⟨e,e0,τ,τ0,?_⟩
  filter_upwards [ev] with n h asp ε a s Y he hY hC sY inv
  refine le_trans ?_ (h asp a s Y he hY hC sY inv)
  have V0 := slab_volume_pos (n:=n) (M:=m n)
  rw [neg_le_sub_iff_le_add,le_add_iff_nonneg_left]
  exact mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun p _ => mul_nonneg δg0.le (sq_nonneg _))
    (sum_nonneg fun p _ => mul_nonneg (by linarith) (sq_nonneg _)))

omit [∀ n,NeZero (m n)] in
/-- Bookkeeping for the equality case: the inner fibres carry `x_p`, the
outer fibres `y_p ≥ x_p`. -/
theorem split_bounds {ι : Type*} [Fintype ι] (w x y : ι → ℝ) (hx : ∀ i,0 ≤ x i) (hxy : ∀ i,x i ≤ y i)
    {η η' c δg lam κ : ℝ} (hη : η ≤ η') (c0 : 0 ≤ c) (δg0 : 0<δg) (lam0 : 0<lam)
    (h : c*((∑ i ∈ univ.filter (fun i => w i<η),δg*x i)+(∑ i ∈ univ.filter (fun i => η ≤ w i),2*lam*y i)) ≤
      2*κ) :
    c*∑ i ∈ univ.filter (fun i => η' ≤ w i),y i ≤ κ/lam ∧ c*∑ i,x i ≤ 2*κ/δg+κ/lam := by
  have y0 (i : ι) : 0 ≤ y i := (hx i).trans (hxy i)
  set I := ∑ i ∈ univ.filter (fun i => w i<η),x i
  set O := ∑ i ∈ univ.filter (fun i => η ≤ w i),y i
  have I0 : 0 ≤ I := sum_nonneg fun i _ => hx i
  have O0 : 0 ≤ O := sum_nonneg fun i _ => y0 i
  have e1 : (∑ i ∈ univ.filter (fun i => w i<η),δg*x i)=δg*I := by rw [mul_sum]
  have e2 : (∑ i ∈ univ.filter (fun i => η ≤ w i),2*lam*y i)=2*lam*O := by rw [mul_sum]
  rw [e1,e2] at h
  have cI : c*I ≤ 2*κ/δg := by
    rw [le_div_iff₀ δg0]; nlinarith [mul_nonneg c0 O0,mul_nonneg c0 I0]
  have cO : c*O ≤ κ/lam := by
    rw [le_div_iff₀ lam0]; nlinarith [mul_nonneg c0 O0,mul_nonneg c0 I0]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ c0) cO
    exact sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun i _ h => hη.trans h)
      (fun i _ _ => y0 i)
  · have sp := sum_filter_add_sum_filter_not univ (fun i => w i<η) x
    have no : (∑ i ∈ univ.filter (fun i => ¬ w i<η),x i) ≤ O := by
      rw [show univ.filter (fun i => ¬ w i<η)=univ.filter (fun i => η ≤ w i) from
        filter_congr fun i _ => not_lt]
      exact sum_le_sum fun i _ => hxy i
    rw [← sp]
    nlinarith [mul_le_mul_of_nonneg_left no c0]

/-- **Lemma le:return-positive, the equality case for the mass**: if the
return form is small, then for every fixed `η'>0` the mass of the fibres with
`|p|≥η'` and the distance of all fibres to `span{1,Ω⁻¹}` are small. -/
theorem return_mass {ν b A : ℝ} (hν : 0<ν) (hm : Tendsto m atTop atTop) (hA : 0≤A) (hb : 0<b)
    {η' θ : ℝ} (hη' : 0<η') (hθ : 0<θ) :
    ∃ κ>0,∃ e>0,∃ τ>0,∀ᶠ n : ℕ in atTop,(n:ℝ) ≤ A*m n → ∀ {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ),
      ε ≤ e → hsN Y ≤ b → hsN (twoLeg (hartreeEnergyRoot n (m n) hν zero_le_one a s) Y) ≤ τ → Yᵀ=Y →
      (∀ (c : Face (m n)) (x y : SlabCoord (Site n (m n))),Y (shiftC c x) (shiftC c y)=Y x y) →
      (∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n (m n) hν zero_le_one a s) t Y Y) ≤ κ →
      4*(slabVolume n (m n))⁻¹*∑ p ∈ univ.filter (fun p : SlabGrid n (m n) => η' ≤ ‖wpt p‖),
          ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p)‖^2 ≤ θ ∧
      4*(slabVolume n (m n))⁻¹*∑ p,‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p)-
          (collisionNull ν hν).starProjection (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p))‖^2 ≤ θ := by
  obtain ⟨δg,δg0,hδg⟩ := collision_gap_distance hν
  obtain ⟨x,x0,hx⟩ := minimum_loss208 hν
  set lam := loss208 ν x
  set D := 2/δg+1/lam
  have D0 : 0<D := by positivity
  set κ := θ/(D+1)
  have κ0 : 0<κ := by positivity
  have κD : κ*D ≤ θ := by
    simp only [κ]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨η,hη,e,e0,τ,τ0,ev⟩ := return_lower hν hm hA hb hδg hx κ0 hη'
  refine ⟨κ,κ0,e,e0,τ,τ0,?_⟩
  filter_upwards [ev] with n h asp ε a s Y he hY hC sY inv hk
  have l := h asp a s Y he hY hC sY inv
  have V0 := slab_volume_pos (n:=n) (M:=m n)
  have P (F : Lp ℂ 2 waveLaw) : ‖F-(collisionNull ν hν).starProjection F‖ ≤ ‖F‖ := by
    rw [← Submodule.starProjection_orthogonal_val]; exact Submodule.norm_starProjection_apply_le _ F
  obtain ⟨c1,c2⟩ := split_bounds (c:=4*(slabVolume n (m n))⁻¹) (κ:=κ) (fun p : SlabGrid n (m n) => ‖wpt p‖)
    (fun p => ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p)-
      (collisionNull ν hν).starProjection (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p))‖^2)
    (fun p => ‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p)‖^2) (fun p => sq_nonneg _)
    (fun p => pow_le_pow_left₀ (norm_nonneg _) (P _) 2) hη.2 (by positivity) δg0 x0 (by beta_reduce; linarith)
  have q1 : κ/lam ≤ κ*D := by
    rw [div_le_iff₀ x0]; simp only [D]
    have : κ*(2/δg+1/lam)*lam=κ*(2/δg)*lam+κ := by field_simp
    rw [this]; nlinarith [mul_pos (mul_pos κ0 (by positivity : (0:ℝ)<2/δg)) x0]
  have q2 : 2*κ/δg+κ/lam=κ*D := by simp only [D]; ring
  exact ⟨c1.trans (q1.trans κD),c2.trans (q2.trans_le κD)⟩

end lower

end
end SlabHeat3D.EulerSum
