import SlabHeat3D.FibreLink

/-! # M3, Lemma le:return-positive: the output in the equality case

"For the output use `𝒜Π=0` inside and the vanishing mass outside." The
opposite-polarization part of the return output, tested against any
symmetric matrix, is small when the return form is small: on inner fibres the
compression is `𝒜` up to a small error and `𝒜` kills `span{1,Ω⁻¹}` (it is
self-adjoint, so this holds with the null vector in either slot); on outer
fibres the compression is uniformly bounded and the mass is small. -/

namespace SlabHeat3D.EulerSum
open MeasureTheory Set Filter Finset Matrix
open scoped Real Topology ComplexConjugate InnerProductSpace Matrix Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

section pieces
variable {n M : ℕ} [NeZero M] {ν : ℝ}

omit [NeZero M] in
theorem eSym_norm (t : ℝ) (k : SlabGrid n M) : ‖eSym ν t k‖=1 := by
  rw [eSym,Complex.norm_exp]; simp

theorem pMul_norm_le {t Bh : ℝ} (hB : ∀ q : SlabGrid n M,‖gridCube205 ν t q‖ ≤ Bh) (p k : SlabGrid n M) :
    ‖pMul ν t p k‖ ≤ 6*Bh := by
  have b1 := hB (p-k); have b2 := hB k
  unfold pMul
  rw [norm_mul,show ‖(3:ℂ)‖=3 by norm_num]
  have : ‖gridCube205 ν t (p-k)*eSym ν t k+gridCube205 ν t k*conj (eSym ν t (p-k))‖ ≤ Bh+Bh := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,eSym_norm,mul_one]; exact b1
    · rw [norm_mul,RCLike.norm_conj,eSym_norm,mul_one]; exact b2
  linarith

/-- **`𝒜Π=0`** with the null vector in either slot. -/
theorem null_inner_le (hν : 0<ν) (g f : Lp ℂ 2 waveLaw) :
    ‖⟪g,bareCollisionOperator ν hν f⟫_ℂ‖ ≤
        ‖bareCollisionOperator ν hν‖*‖g‖*‖f-(collisionNull ν hν).starProjection f‖ ∧
      ‖⟪f,bareCollisionOperator ν hν g⟫_ℂ‖ ≤
        ‖bareCollisionOperator ν hν‖*‖g‖*‖f-(collisionNull ν hν).starProjection f‖ := by
  set A := bareCollisionOperator ν hν
  have hk : (collisionNull ν hν).starProjection f ∈ LinearMap.ker (A : Lp ℂ 2 waveLaw →ₗ[ℂ] Lp ℂ 2 waveLaw) := by
    rw [collision_null_eq hν]; exact Submodule.starProjection_apply_mem _ f
  have z : A ((collisionNull ν hν).starProjection f)=0 := LinearMap.mem_ker.1 hk
  have b : ‖A f‖ ≤ ‖A‖*‖f-(collisionNull ν hν).starProjection f‖ := by
    have e : A f=A (f-(collisionNull ν hν).starProjection f) := by rw [map_sub,z,sub_zero]
    rw [e]; exact A.le_opNorm _
  constructor
  · calc ‖⟪g,A f⟫_ℂ‖ ≤ ‖g‖*‖A f‖ := norm_inner_le_norm _ _
      _ ≤ ‖g‖*(‖A‖*‖f-(collisionNull ν hν).starProjection f‖) := mul_le_mul_of_nonneg_left b (norm_nonneg _)
      _ = _ := by ring
  · rw [← (bare_collision_isPositive hν).inner_left_eq_inner_right]
    calc ‖⟪A f,g⟫_ℂ‖ ≤ ‖A f‖*‖g‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖*‖f-(collisionNull ν hν).starProjection f‖)*‖g‖ := mul_le_mul_of_nonneg_right b (norm_nonneg _)
      _ = _ := by ring

/-- The bare return between two opposite-polarization parts, integrated up to
`H`, is the real part of the sum of the fibre compressions. -/
theorem bare_int_pair (hν : 0<ν) (H : ℝ) {X Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (sX : Xᵀ=X) (sY : Yᵀ=Y) :
    ∫ t in (0:ℝ)..H,bareForm ν t (oppPart X) (oppPart Y)=
      (∑ p,∫ t in (0:ℝ)..H,compC ν t p (fib X p) (fib Y p)).re := by
  have e1 : ((∫ t in (0:ℝ)..H,bareForm ν t (oppPart X) (oppPart Y) : ℝ) : ℂ)=
      ∫ t in (0:ℝ)..H,((bareForm ν t (oppPart X) (oppPart Y) : ℝ) : ℂ) := intervalIntegral.integral_ofReal.symm
  have e2 : ∫ t in (0:ℝ)..H,((bareForm ν t (oppPart X) (oppPart Y) : ℝ) : ℂ)=
      ∫ t in (0:ℝ)..H,∑ p,compC ν t p (fib X p) (fib Y p) :=
    intervalIntegral.integral_congr (fun t _ => bare_form_comp hν t sX sY)
  rw [intervalIntegral.integral_finset_sum (fun p _ => (compC_t_cont hν p _ _).intervalIntegrable 0 H)] at e2
  have := congrArg Complex.re (e1.trans e2)
  rwa [Complex.ofReal_re] at this

end pieces

/-- Cauchy–Schwarz with a weight. -/
theorem cs_weight {ι : Type*} (s : Finset ι) {c : ℝ} (c0 : 0 ≤ c) (a w : ι → ℝ) :
    c*∑ i ∈ s,a i*w i ≤ Real.sqrt (c*∑ i ∈ s,a i^2)*Real.sqrt (c*∑ i ∈ s,w i^2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt c*a i) (fun i => Real.sqrt c*w i)
  have e1 : ∑ i ∈ s,(Real.sqrt c*a i)*(Real.sqrt c*w i)=c*∑ i ∈ s,a i*w i := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [show Real.sqrt c*a i*(Real.sqrt c*w i)=(Real.sqrt c*Real.sqrt c)*(a i*w i) by ring,
      Real.mul_self_sqrt c0]
  have e2 (f : ι → ℝ) : ∑ i ∈ s,(Real.sqrt c*f i)^2=c*∑ i ∈ s,f i^2 := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [mul_pow,Real.sq_sqrt c0]
  rw [e1,e2,e2] at h; exact h

section bounds
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- The fibre compressions integrated up to `H` are bounded uniformly in the
fibre and the board. -/
theorem comp_int_le {ν : ℝ} (hν : 0<ν) (hm : Tendsto m atTop atTop) {H : ℝ} (H0 : 0 ≤ H) :
    ∃ L ≥ (0:ℝ),∀ᶠ n in atTop,∀ (p : SlabGrid n (m n)) (g f : SlabGrid n (m n) → ℂ),
      ‖∫ t in (0:ℝ)..H,compC ν t p g f‖ ≤ 4*(slabVolume n (m n))⁻¹*(L*
        (‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) g‖*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) f‖)) := by
  obtain ⟨Bh,Bh0,hB⟩ := cube_bound hν hm H
  obtain ⟨Kb,Kb0,hK⟩ := ker_bound hν hm H
  refine ⟨6*Bh*H+Kb*H,by positivity,?_⟩
  filter_upwards [hB,hK] with n hB hK p g f
  have V0 := slab_volume_pos (n:=n) (M:=m n)
  rw [int_comp hν H p g f,norm_mul]
  have n4 : ‖(4:ℂ)*(slabVolume n (m n):ℂ)⁻¹‖=4*(slabVolume n (m n))⁻¹ := by
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg V0.le]; norm_num
  rw [n4]
  refine mul_le_mul_of_nonneg_left (gridForm_le _ _ (by positivity) (by positivity) (fun k => ?_)
    (fun k k' => ?_) g f) (by positivity)
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=H) (C:=6*Bh)
      (f:=fun t => pMul ν t p k) (fun t ht => by
        rw [uIoc_of_le H0] at ht
        exact pMul_norm_le (hB t ⟨ht.1.le,ht.2⟩) p k)
    rwa [sub_zero,abs_of_nonneg H0] at this
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=H) (C:=Kb)
      (f:=fun t => pKer ν t p k k') (fun t ht => by
        rw [uIoc_of_le H0] at ht
        exact hK t ⟨ht.1.le,ht.2⟩ p k k')
    rwa [sub_zero,abs_of_nonneg H0] at this

end bounds

section sum
variable {n M : ℕ} [NeZero M]

/-- **The output on one board**, from the inner comparison with `𝒜`, the
uniform bound, the mass of the test fibres `u_p`, and the smallness of the
outer mass and of `(I-Π)v_p` for the null fibres `v_p`; either slot. -/
theorem fibre_output {ν : ℝ} (hν : 0<ν) {H η ε₂ L r B Xn : ℝ}
    (hε₂ : 0 ≤ ε₂) (L0 : 0 ≤ L) (r0 : 0 ≤ r) (B0 : 0 ≤ B) (X0 : 0 ≤ Xn)
    (hin : ∀ p : SlabGrid n M,‖wpt p‖<η → ∀ g f : SlabGrid n M → ℂ,
      ‖(∫ t in (0:ℝ)..H,compC ν t p g f)-4*(slabVolume n M:ℂ)⁻¹*⟪cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) g,
        bareCollisionOperator ν hν (cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) f)⟫_ℂ‖ ≤
      ε₂*(4*(slabVolume n M)⁻¹*(‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) g‖*
        ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) f‖)))
    (hL : ∀ (p : SlabGrid n M) (g f : SlabGrid n M → ℂ),
      ‖∫ t in (0:ℝ)..H,compC ν t p g f‖ ≤ 4*(slabVolume n M)⁻¹*(L*
        (‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) g‖*‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) f‖)))
    (u v : SlabGrid n M → SlabGrid n M → ℂ)
    (hu : 4*(slabVolume n M)⁻¹*∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (u p)‖^2 ≤ (2*Xn)^2)
    (hx : 4*(slabVolume n M)⁻¹*∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p)-
      (collisionNull ν hν).starProjection (cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p))‖^2 ≤ r^2)
    (hy : 4*(slabVolume n M)⁻¹*∑ p,‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p)‖^2 ≤ (2*B)^2)
    (hz : 4*(slabVolume n M)⁻¹*∑ p ∈ univ.filter (fun p : SlabGrid n M => η ≤ ‖wpt p‖),
      ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p)‖^2 ≤ r^2) :
    ‖∑ p,∫ t in (0:ℝ)..H,compC ν t p (u p) (v p)‖ ≤ 2*Xn*((‖bareCollisionOperator ν hν‖+L)*r+2*ε₂*B) ∧
    ‖∑ p,∫ t in (0:ℝ)..H,compC ν t p (v p) (u p)‖ ≤ 2*Xn*((‖bareCollisionOperator ν hν‖+L)*r+2*ε₂*B) := by
  have V0 := slab_volume_pos (n:=n) (M:=M)
  set c := 4*(slabVolume n M)⁻¹
  have c0 : 0 ≤ c := by positivity
  have cC : (4:ℂ)*(slabVolume n M:ℂ)⁻¹=((c:ℝ):ℂ) := by simp only [c]; push_cast; ring
  set Aop := ‖bareCollisionOperator ν hν‖
  have A0 : 0 ≤ Aop := norm_nonneg _
  set G := fun p => ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (u p)‖
  set x := fun p => ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p)-
      (collisionNull ν hν).starProjection (cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p))‖
  set y := fun p => ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p)‖
  set z := fun p : SlabGrid n M => if η ≤ ‖wpt p‖ then y p else 0
  have nc (w : ℂ) : ‖((c:ℝ):ℂ)*w‖=c*‖w‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg c0]
  -- the bound on each fibre
  have per (p : SlabGrid n M) : ‖∫ t in (0:ℝ)..H,compC ν t p (u p) (v p)‖ ≤ c*(G p*(Aop*x p+ε₂*y p+L*z p)) ∧
      ‖∫ t in (0:ℝ)..H,compC ν t p (v p) (u p)‖ ≤ c*(G p*(Aop*x p+ε₂*y p+L*z p)) := by
    have g0 : 0 ≤ G p := norm_nonneg _
    have x0 : 0 ≤ x p := norm_nonneg _
    have y0 : 0 ≤ y p := norm_nonneg _
    by_cases hp : ‖wpt p‖<η
    · have hz0 : z p=0 := by simp only [z,if_neg (not_le.2 hp)]
      rw [hz0,mul_zero,add_zero]
      obtain ⟨n1,n2⟩ := null_inner_le hν (cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (u p))
        (cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p))
      have i1 := hin p hp (u p) (v p)
      have i2 := hin p hp (v p) (u p)
      rw [cC] at i1 i2
      have t1 := norm_sub_norm_le (∫ t in (0:ℝ)..H,compC ν t p (u p) (v p))
        (((c:ℝ):ℂ)*⟪cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (u p),
          bareCollisionOperator ν hν (cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p))⟫_ℂ)
      have t2 := norm_sub_norm_le (∫ t in (0:ℝ)..H,compC ν t p (v p) (u p))
        (((c:ℝ):ℂ)*⟪cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (v p),
          bareCollisionOperator ν hν (cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (u p))⟫_ℂ)
      rw [nc] at t1 t2
      have m1 := mul_le_mul_of_nonneg_left n1 c0
      have m2 := mul_le_mul_of_nonneg_left n2 c0
      constructor
      · nlinarith
      · nlinarith
    · have hz1 : z p=y p := by simp only [z,if_pos (not_lt.1 hp)]
      rw [hz1]
      have o1 := hL p (u p) (v p)
      have o2 := hL p (v p) (u p)
      have e : c*(G p*(Aop*x p+ε₂*y p+L*y p))=c*(L*(G p*y p))+c*(G p*(Aop*x p+ε₂*y p)) := by ring
      have q : 0 ≤ c*(G p*(Aop*x p+ε₂*y p)) := by positivity
      constructor
      · rw [e]; linarith
      · rw [e]; have : c*(L*(y p*G p))=c*(L*(G p*y p)) := by ring
        linarith
  -- Cauchy–Schwarz on each of the three terms
  have sG : Real.sqrt (c*∑ p,G p^2) ≤ 2*Xn := (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq (by positivity))
  have sx : Real.sqrt (c*∑ p,x p^2) ≤ r := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq r0)
  have sy : Real.sqrt (c*∑ p,y p^2) ≤ 2*B := (Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_sq (by positivity))
  have ez : ∑ p,z p^2=∑ p ∈ univ.filter (fun p : SlabGrid n M => η ≤ ‖wpt p‖),y p^2 := by
    rw [sum_filter]; refine sum_congr rfl fun p _ => ?_
    simp only [z]; split_ifs <;> simp
  have sz : Real.sqrt (c*∑ p,z p^2) ≤ r := by
    rw [ez]; exact (Real.sqrt_le_sqrt hz).trans_eq (Real.sqrt_sq r0)
  have cs (w : SlabGrid n M → ℝ) {R : ℝ} (sw : Real.sqrt (c*∑ p,w p^2) ≤ R) : c*∑ p,G p*w p ≤ 2*Xn*R :=
    (cs_weight univ c0 G w).trans (mul_le_mul sG sw (Real.sqrt_nonneg _) (by positivity))
  have total : ∑ p,c*(G p*(Aop*x p+ε₂*y p+L*z p)) ≤ 2*Xn*((Aop+L)*r+2*ε₂*B) := by
    have e : ∑ p,c*(G p*(Aop*x p+ε₂*y p+L*z p))=
        Aop*(c*∑ p,G p*x p)+ε₂*(c*∑ p,G p*y p)+L*(c*∑ p,G p*z p) := by
      simp only [mul_sum,← sum_add_distrib]; refine sum_congr rfl fun p _ => ?_; ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_left (cs x sx) A0
    have a2 := mul_le_mul_of_nonneg_left (cs y sy) hε₂
    have a3 := mul_le_mul_of_nonneg_left (cs z sz) L0
    nlinarith
  constructor
  · exact (norm_sum_le _ _).trans ((sum_le_sum fun p _ => (per p).1).trans total)
  · exact (norm_sum_le _ _).trans ((sum_le_sum fun p _ => (per p).2).trans total)

end sum

section output
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- **Lemma le:return-positive, the equality case for the output**: if the
return form of an approximate null vector `Y` is small, then the
opposite-polarization part of the output of `D_n` and of `D_n^*` on `Y` is
small: tested against `X°` for every symmetric `X`, it is at most `θ‖X‖`. -/
theorem return_output {ν b A : ℝ} (hν : 0<ν) (hm : Tendsto m atTop atTop) (hA : 0≤A) (hb : 0<b)
    {θ : ℝ} (hθ : 0<θ) :
    ∃ κ>0,∃ e>0,∃ τ>0,∀ᶠ n : ℕ in atTop,(n:ℝ) ≤ A*m n → ∀ {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4)
      (Y : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ),
      ε ≤ e → hsN Y ≤ b → hsN (twoLeg (hartreeEnergyRoot n (m n) hν zero_le_one a s) Y) ≤ τ → Yᵀ=Y →
      (∀ (c : Face (m n)) (x y : SlabCoord (Site n (m n))),Y (shiftC c x) (shiftC c y)=Y x y) →
      (∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n (m n) hν zero_le_one a s) t Y Y) ≤ κ →
      ∀ X : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ,Xᵀ=X →
        |∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n (m n) hν zero_le_one a s) t (oppPart X) Y| ≤
          θ*hsN X ∧
        |∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n (m n) hν zero_le_one a s) t Y (oppPart X)| ≤
          θ*hsN X := by
  set ε₂ := θ/(16*b)
  have ε20 : 0<ε₂ := by positivity
  obtain ⟨H₀,H00,hin⟩ := inner_fibre hν hm ε20
  obtain ⟨H,hH,n₀,e₁,e10,τ₁,τ10,rt⟩ :=
    ((eventually_ge_atTop H₀).and (return_truncate hν hb hA (δ:=θ/4) (by positivity))).exists
  have H0 : 0 ≤ H := H00.trans hH
  obtain ⟨η,η0,hη⟩ := hin H hH
  obtain ⟨L,L0,hL⟩ := comp_int_le hν hm H0
  obtain ⟨K,K0,hK⟩ := bare_form_le hν H
  set Aop := ‖bareCollisionOperator ν hν‖
  have Aop0 : 0 ≤ Aop := norm_nonneg _
  set r := θ/(8*(Aop+L+1))
  have r0 : 0<r := by positivity
  obtain ⟨κ,κ0,e₂,e20,τ₂,τ20,hmass⟩ := return_mass hν hm hA hb (η':=η) (θ:=r^2) η0 (by positivity)
  set W := H*K
  have W0 : 0 ≤ W := by positivity
  set σ := θ*ν/(2*(W+1))
  have σ0 : 0<σ := by positivity
  obtain ⟨τ₃,τ30,e₃,e30,n₃,sn⟩ := spin_null hν hb σ0
  refine ⟨κ,κ0,min e₁ (min e₂ e₃),lt_min e10 (lt_min e20 e30),min τ₁ (min τ₂ τ₃),
    lt_min τ10 (lt_min τ20 τ30),?_⟩
  filter_upwards [hη,hL,hmass,eventually_ge_atTop (max n₀ n₃)] with n hη hL hmass hn asp ε a s Y he hY hC sY
    inv hk X sX
  have he1 : ε ≤ e₁ := he.trans (min_le_left _ _)
  have he2 : ε ≤ e₂ := he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he3 : ε ≤ e₃ := he.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC1 := hC.trans (min_le_left _ _)
  have hC2 := hC.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC3 := hC.trans ((min_le_right _ _).trans (min_le_right _ _))
  have V0 := slab_volume_pos (n:=n) (M:=m n)
  obtain ⟨mo,mp⟩ := hmass asp a s Y he2 hY hC2 sY inv hk
  -- the same-polarization part of `Y`
  have sp := sn n (m n) a s Y ((le_max_right _ _).trans hn) he3 hY hC3
  have ss := same_small hν Y
  have hS : W*hsN (samePart Y) ≤ θ/4 := by
    have q1 : 2*ν*hsN (samePart Y) ≤ θ*ν/(2*(W+1)) := ss.trans sp.le
    have q2 : 2*ν*hsN (samePart Y)*(2*(W+1)) ≤ θ*ν := by
      have h := mul_le_mul_of_nonneg_right q1 (by positivity : (0:ℝ) ≤ 2*(W+1))
      rwa [div_mul_cancel₀ _ (by positivity)] at h
    have q3 : ν*(4*(hsN (samePart Y)*(W+1))) ≤ ν*θ := by linarith
    have q4 := le_of_mul_le_mul_left q3 hν
    nlinarith [hsN_nonneg (samePart Y)]
  have hOX := opp_le X
  have hOY : hsN (oppPart Y) ≤ b := (opp_le Y).trans hY
  have Sdef : samePart Y=Y-oppPart Y := eq_sub_of_add_eq' (opp_add_same Y)
  have intK (P Q : Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ) :
      |∫ t in (0:ℝ)..H,bareForm ν t P Q| ≤ K*hsN P*hsN Q*H := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=H) (C:=K*hsN P*hsN Q)
      (f:=fun t => bareForm ν t P Q) (fun t ht => by
        rw [uIoc_of_le H0] at ht
        rw [Real.norm_eq_abs]; exact hK n (m n) t ⟨ht.1.le,ht.2⟩ P Q)
    rwa [Real.norm_eq_abs,sub_zero,abs_of_nonneg H0] at this
  have same1 : |(∫ t in (0:ℝ)..H,bareForm ν t (oppPart X) Y)-
      ∫ t in (0:ℝ)..H,bareForm ν t (oppPart X) (oppPart Y)| ≤ θ/4*hsN X := by
    rw [← intervalIntegral.integral_sub ((bare_form_cont hν _ _).intervalIntegrable 0 H)
      ((bare_form_cont hν _ _).intervalIntegrable 0 H)]
    have e : (fun t => bareForm ν t (oppPart X) Y-bareForm ν t (oppPart X) (oppPart Y))=
        fun t => bareForm ν t (oppPart X) (samePart Y) := by
      funext t; rw [Sdef,bare_form_sub_right]
    rw [e]
    refine (intK _ _).trans ?_
    have : K*hsN (oppPart X)*hsN (samePart Y)*H=hsN (oppPart X)*(W*hsN (samePart Y)) := by
      simp only [W]; ring
    rw [this]
    exact (mul_le_mul_of_nonneg_left hS (hsN_nonneg _)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hOX (by positivity))
  have same2 : |(∫ t in (0:ℝ)..H,bareForm ν t Y (oppPart X))-
      ∫ t in (0:ℝ)..H,bareForm ν t (oppPart Y) (oppPart X)| ≤ θ/4*hsN X := by
    rw [← intervalIntegral.integral_sub ((bare_form_cont hν _ _).intervalIntegrable 0 H)
      ((bare_form_cont hν _ _).intervalIntegrable 0 H)]
    have e : (fun t => bareForm ν t Y (oppPart X)-bareForm ν t (oppPart Y) (oppPart X))=
        fun t => bareForm ν t (samePart Y) (oppPart X) := by
      funext t; rw [Sdef,bare_form_sub_left]
    rw [e]
    refine (intK _ _).trans ?_
    have : K*hsN (samePart Y)*hsN (oppPart X)*H=hsN (oppPart X)*(W*hsN (samePart Y)) := by
      simp only [W]; ring
    rw [this]
    exact (mul_le_mul_of_nonneg_left hS (hsN_nonneg _)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hOX (by positivity))
  -- the fibres
  have hu : 4*(slabVolume n (m n))⁻¹*∑ p,‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib X p)‖^2 ≤
      (2*hsN X)^2 := by
    rw [fib_energy]
    have : 4*(slabVolume n (m n))⁻¹*(slabVolume n (m n)/2*hsN (oppPart X)^2)=2*hsN (oppPart X)^2 := by
      field_simp; ring
    rw [this]; nlinarith [hsN_nonneg (oppPart X)]
  have hy : 4*(slabVolume n (m n))⁻¹*∑ p,‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (fib Y p)‖^2 ≤ (2*b)^2 := by
    rw [fib_energy]
    have : 4*(slabVolume n (m n))⁻¹*(slabVolume n (m n)/2*hsN (oppPart Y)^2)=2*hsN (oppPart Y)^2 := by
      field_simp; ring
    rw [this]; nlinarith [hsN_nonneg (oppPart Y)]
  obtain ⟨f1,f2⟩ := fibre_output hν ε20.le L0 r0.le hb.le (hsN_nonneg X) hη hL (fib X) (fib Y) hu mp hy mo
  have fb : 2*hsN X*((Aop+L)*r+2*ε₂*b) ≤ θ/2*hsN X := by
    have q1 : (Aop+L)*r ≤ θ/8 := by
      simp only [r]; rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have q2 : 2*ε₂*b=θ/8 := by simp only [ε₂]; field_simp; ring
    nlinarith [hsN_nonneg X]
  have b1 := (Complex.abs_re_le_norm _).trans (f1.trans fb)
  have b2 := (Complex.abs_re_le_norm _).trans (f2.trans fb)
  rw [← bare_int_pair hν H sX sY] at b1
  rw [← bare_int_pair hν H sY sX] at b2
  obtain ⟨r1,r2⟩ := rt n (m n) asp a s Y ((le_max_left _ _).trans hn) he1 hY hC1 (oppPart X)
  have r1' : θ/4*hsN (oppPart X) ≤ θ/4*hsN X := mul_le_mul_of_nonneg_left hOX (by positivity)
  constructor
  · have := abs_sub_le (∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n (m n) hν zero_le_one a s) t (oppPart X) Y)
      (∫ t in (0:ℝ)..H,bareForm ν t (oppPart X) Y) 0
    have := abs_sub_le (∫ t in (0:ℝ)..H,bareForm ν t (oppPart X) Y)
      (∫ t in (0:ℝ)..H,bareForm ν t (oppPart X) (oppPart Y)) 0
    simp only [sub_zero] at *
    linarith
  · have := abs_sub_le (∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n (m n) hν zero_le_one a s) t Y (oppPart X))
      (∫ t in (0:ℝ)..H,bareForm ν t Y (oppPart X)) 0
    have := abs_sub_le (∫ t in (0:ℝ)..H,bareForm ν t Y (oppPart X))
      (∫ t in (0:ℝ)..H,bareForm ν t (oppPart Y) (oppPart X)) 0
    simp only [sub_zero] at *
    linarith

end output

end
end SlabHeat3D.EulerSum
