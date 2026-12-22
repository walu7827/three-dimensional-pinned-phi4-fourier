import SlabHeat3D.FibreOuter
import SlabHeat3D.NullSpan

/-! # M3, Lemma le:return-positive: summing over fibres

Paper (proof of Lemma le:return-positive): "Summing, the real part controls
`c∑‖(I-Π)f_p‖²` on the inner region by Proposition pr:gap and
`2λ_*∑‖f_p‖²` on the outer region, up to an arbitrarily small error."

The inner bound (`inner_fibre`) compares the compression on a fibre with
`|p|<η` to `4/V` times the collision form, which controls the distance to
`span{1,Ω⁻¹}` by pr:gap (`collision_gap_distance`); the outer bound
(`outer_fibre`) holds for every `η`. Fibres with nonzero transverse momentum
carry no mass (transverse translation invariance). The remaining error is
`ε` times the total mass plus a constant times the total mismatch mass
`∑_p‖(Ω(k)-Ω(p-k))f_p‖²`, which Lemma le:fibre makes vanish.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
open scoped Real Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable {ν : ℝ}

theorem compC_zero_fun (hν : 0<ν) (t : ℝ) {n M : ℕ} [NeZero M] (p : SlabGrid n M) :
    EulerSum.compC ν t p (fun _ => 0) (fun _ => 0)=0 := by
  rw [EulerSum.comp_explicit hν]; simp [EulerSum.gridForm]

theorem cellLp_zero_norm {n M : ℕ} [NeZero M] :
    ‖cellLp (N₁:=n+1) (N₂:=M) (N₃:=M) (fun _ : SlabGrid n M => (0:ℂ))‖=0 := by
  have := cellLp_norm_sq (N₁:=n+1) (N₂:=M) (N₃:=M) (fun _ : SlabGrid n M => (0:ℂ))
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,
    mul_zero] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

/-- **Summing the inner and outer bounds over fibres.** For a gap constant `δ` of pr:gap, a lower
bound `lam` of `λ`, every `ε>0` and every `η₁>0` there are `H`, `η≤η₁` and `C` such that for all large
slabs and all fibre families supported on total momenta `(p₁,0,0)`, the real part of the summed
compression integrated up to `H` is at least `4/V` times
`δ∑_{|p|<η}‖(I-Π)f_p‖²+2 lam∑_{|p|≥η}‖f_p‖²-ε∑‖f_p‖²-C∑‖(Ω(k)-Ω(p-k))f_p‖²`. -/
theorem fibre_sum (hν : 0<ν) (hm : Tendsto m atTop atTop) {δ lam : ℝ}
    (hδ : ∀ F : Lp ℂ 2 waveLaw,δ*‖F-(collisionNull ν hν).starProjection F‖^2 ≤
      RCLike.re ⟪bareCollisionOperator ν hν F,F⟫_ℂ)
    (hlam : ∀ x,lam ≤ EulerSum.loss208 ν x) {ε : ℝ} (hε : 0<ε) {η₁ : ℝ} (hη₁ : 0<η₁) :
    ∃ H₀ ≥ (0:ℝ),∀ H ≥ H₀,∃ η ∈ Ioc 0 η₁,∃ C ≥ (0:ℝ),∀ᶠ n in atTop,∀ f : SlabGrid n (m n) → SlabGrid n (m n) → ℂ,
      (∀ p : SlabGrid n (m n),p.2 ≠ 0 → f p=fun _ => 0) →
      4*(slabVolume n (m n))⁻¹*(
        (∑ p ∈ univ.filter (fun p : SlabGrid n (m n) => ‖EulerSum.wpt p‖<η),
          δ*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (f p)-
            (collisionNull ν hν).starProjection (cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (f p))‖^2)+
        (∑ p ∈ univ.filter (fun p : SlabGrid n (m n) => η ≤ ‖EulerSum.wpt p‖),
          2*lam*‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (f p)‖^2)-
        ε*∑ p,‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (f p)‖^2-
        C*∑ p,‖cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n)
          (fun k => ((EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k):ℝ):ℂ)*f p k)‖^2) ≤
      ∑ p,(∫ t in (0:ℝ)..H,EulerSum.compC ν t p (f p) (f p)).re := by
  obtain ⟨H₁,H10,hin⟩ := inner_fibre hν hm hε
  obtain ⟨H₂,H20,hout⟩ := outer_fibre hν hm hlam hε
  refine ⟨max H₁ H₂,H10.trans (le_max_left _ _),fun H hH => ?_⟩
  obtain ⟨η₀,η00,hη₀⟩ := hin H ((le_max_left _ _).trans hH)
  set η := min η₀ η₁
  have η0 : 0<η := lt_min η00 hη₁
  obtain ⟨C,hC⟩ := hout H ((le_max_right _ _).trans hH) η η0
  refine ⟨η,⟨η0,min_le_right _ _⟩,max C 0,le_max_right _ _,?_⟩
  filter_upwards [hη₀,hC] with n hi ho f hf
  set A := 4*(slabVolume n (m n))⁻¹
  have A0 : 0 ≤ A := by have := slab_volume_pos (n:=n) (M:=m n); positivity
  have Ac : (4:ℂ)*(slabVolume n (m n):ℂ)⁻¹=((A:ℝ):ℂ) := by simp only [A]; push_cast; ring
  set F := fun p => cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n) (f p)
  set D := fun p => cellLp (N₁:=n+1) (N₂:=m n) (N₃:=m n)
    (fun k => ((EulerSum.gridFreq ν k-EulerSum.gridFreq ν (p-k):ℝ):ℂ)*f p k)
  set lb := fun p => (if ‖EulerSum.wpt p‖<η then δ*‖F p-(collisionNull ν hν).starProjection (F p)‖^2
    else 2*lam*‖F p‖^2)-ε*‖F p‖^2-max C 0*‖D p‖^2
  have per (p : SlabGrid n (m n)) : A*lb p ≤ (∫ t in (0:ℝ)..H,EulerSum.compC ν t p (f p) (f p)).re := by
    have Dn : 0 ≤ ‖D p‖^2 := sq_nonneg _
    have Cm : C*‖D p‖^2 ≤ max C 0*‖D p‖^2 := mul_le_mul_of_nonneg_right (le_max_left C 0) Dn
    by_cases hp : ‖EulerSum.wpt p‖<η
    · -- the inner region
      have h := hi p (hp.trans_le (min_le_left _ _)) (f p) (f p)
      rw [Ac] at h
      have re := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
      rw [Complex.sub_re,Complex.re_ofReal_mul] at re
      have g := hδ (F p)
      have ic : RCLike.re ⟪bareCollisionOperator ν hν (F p),F p⟫_ℂ=(⟪F p,bareCollisionOperator ν hν (F p)⟫_ℂ).re := by
        rw [← inner_conj_symm (F p) (bareCollisionOperator ν hν (F p)),Complex.conj_re]; rfl
      rw [ic] at g
      simp only [lb,hp,if_true]
      have m0 : 0 ≤ max C 0*‖D p‖^2 := mul_nonneg (le_max_right _ _) Dn
      have : A*(δ*‖F p-(collisionNull ν hν).starProjection (F p)‖^2) ≤
          A*(⟪F p,bareCollisionOperator ν hν (F p)⟫_ℂ).re := mul_le_mul_of_nonneg_left g A0
      have e1 : ε*(A*(‖F p‖*‖F p‖))=A*(ε*‖F p‖^2) := by ring
      nlinarith [mul_nonneg A0 m0]
    · -- the outer region
      have hp' : η ≤ ‖EulerSum.wpt p‖ := not_lt.1 hp
      simp only [lb,hp,if_false]
      by_cases h2 : p.2=0
      · have h := ho p h2 hp' (f p)
        have : A*((2*lam-ε)*‖F p‖^2-C*‖D p‖^2) ≥ A*(2*lam*‖F p‖^2-ε*‖F p‖^2-max C 0*‖D p‖^2) :=
          mul_le_mul_of_nonneg_left (by linarith) A0
        linarith
      · have z := hf p h2
        have F0 : ‖F p‖=0 := by simp only [F,z]; exact cellLp_zero_norm
        have D0 : ‖D p‖=0 := by simp only [D,z,mul_zero]; exact cellLp_zero_norm
        rw [F0,D0,z]
        simp only [compC_zero_fun hν,intervalIntegral.integral_zero,Complex.zero_re]
        norm_num
  have tot := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (SlabGrid n (m n)))) => per p
  refine le_trans (le_of_eq ?_) tot
  rw [← Finset.mul_sum]
  simp only [lb,Finset.sum_sub_distrib,Finset.sum_ite,← Finset.mul_sum,not_lt]
  rfl

/-! ## The null space on the grid

`Π` projects onto `span{1,Ω⁻¹}` in `L²`; the final step of the paper compares
fibre functions on the grid with `a+bΩ⁻¹` sampled at the grid points. The
coefficients of `a+bΩ⁻¹` are bounded by its norm (`1` and `Ω⁻¹` are
independent), and the step function of the sampled `Ω⁻¹` is uniformly close to
`Ω⁻¹` on fine grids. -/

section nullgrid

/-- The coefficient map `(a,b)↦a+bΩ⁻¹`. -/
def nullCoef (hν : 0<ν) : ℂ × ℂ →ₗ[ℂ] Lp ℂ 2 waveLaw :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight nullOne+(LinearMap.snd ℂ ℂ ℂ).smulRight (nullInv ν hν)

theorem nullCoef_apply (hν : 0<ν) (a b : ℂ) : nullCoef hν (a,b)=a • nullOne+b • nullInv ν hν := by
  simp [nullCoef]

theorem nullOne_ae : (nullOne : SlabWave → ℂ) =ᵐ[waveLaw] fun _ => 1 := MemLp.coeFn_toLp _

theorem nullInv_ae (hν : 0<ν) :
    (nullInv ν hν : SlabWave → ℂ) =ᵐ[waveLaw] fun w => ((legFreq ν w:ℂ))⁻¹ := MemLp.coeFn_toLp _

theorem nullCoef_injective (hν : 0<ν) : Function.Injective (nullCoef hν) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨a,b⟩ h
  rw [nullCoef_apply] at h
  have h0 : ((a • nullOne+b • nullInv ν hν : Lp ℂ 2 waveLaw) : SlabWave → ℂ) =ᵐ[waveLaw] 0 := by
    rw [h]; exact Lp.coeFn_zero _ _ _
  have ae : (fun w => a+b*((legFreq ν w:ℂ))⁻¹) =ᵐ[waveLaw] fun _ => 0 := by
    filter_upwards [h0,Lp.coeFn_add (a • nullOne) (b • nullInv ν hν),
      Lp.coeFn_smul a (nullOne : Lp ℂ 2 waveLaw),Lp.coeFn_smul b (nullInv ν hν),nullOne_ae,
      nullInv_ae hν] with w e0 e1 e2 e3 e4 e5
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e0 e1 e2 e3
    rw [e1,e2,e3,e4,e5] at e0
    linear_combination e0
  have hc : Continuous (fun w => a+b*((legFreq ν w:ℂ))⁻¹) :=
    continuous_const.add (continuous_const.mul (invFreq_cont hν))
  have ev := (Continuous.ae_eq_iff_eq waveLaw hc continuous_const).1 ae
  obtain ⟨wA,wB,-,-,ne⟩ := band_two_points hν (ψ:=fun _ => 1) continuous_const (x₀:=0) (by norm_num)
    (by norm_num)
  have eA := congrFun ev wA; have eB := congrFun ev wB
  simp only at eA eB
  have ne' : ((legFreq ν wA:ℂ))⁻¹-((legFreq ν wB:ℂ))⁻¹ ≠ 0 := by
    rw [sub_ne_zero,← Complex.ofReal_inv,← Complex.ofReal_inv]; exact_mod_cast ne
  have hb : b=0 := by
    have : b*(((legFreq ν wA:ℂ))⁻¹-((legFreq ν wB:ℂ))⁻¹)=0 := by linear_combination eA-eB
    exact (mul_eq_zero.1 this).resolve_right ne'
  have ha : a=0 := by rw [hb,zero_mul,add_zero] at eA; exact eA
  rw [ha,hb]; rfl

/-- **The coefficient of `Ω⁻¹` is bounded by the norm of `a+bΩ⁻¹`.** -/
theorem null_coef_bound (hν : 0<ν) : ∃ K : ℝ,0<K ∧ ∀ a b : ℂ,‖b‖ ≤ K*‖a • nullOne+b • nullInv ν hν‖ := by
  obtain ⟨K,K0,hK⟩ := (nullCoef hν).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (nullCoef_injective hν))
  refine ⟨K,K0,fun a b => ?_⟩
  have := hK.le_mul_dist (a,b) 0
  rw [dist_zero_right,map_zero,dist_zero_right,nullCoef_apply] at this
  exact (norm_snd_le (a,b)).trans this

/-- **The sampled `Ω⁻¹` as a step function is uniformly close to `Ω⁻¹`** on fine grids. -/
theorem inv_step_close (hν : 0<ν) {ε : ℝ} (hε : 0<ε) :
    ∃ h₀>0,∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃],2*π/N₁+2*π/N₂+2*π/N₃<h₀ →
      ‖nullInv ν hν-cellLp (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (fun j => ((legFreq ν (cellPoint3 j):ℂ))⁻¹)‖ ≤ ε := by
  have uc := CompactSpace.uniformContinuous_of_continuous (invFreq_cont hν (ν:=ν))
  obtain ⟨h₀,h00,hh⟩ := Metric.uniformContinuous_iff.1 uc ε hε
  refine ⟨h₀,h00,fun N₁ N₂ N₃ _ _ _ mesh => ?_⟩
  have b := Lp.norm_le_of_ae_bound (μ:=waveLaw) (p:=2) (C:=ε)
    (f:=nullInv ν hν-cellLp (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (fun j => ((legFreq ν (cellPoint3 j):ℂ))⁻¹)) hε.le (by
      filter_upwards [Lp.coeFn_sub (nullInv ν hν) (cellLp (N₁:=N₁) (N₂:=N₂) (N₃:=N₃)
        (fun j => ((legFreq ν (cellPoint3 j):ℂ))⁻¹)),nullInv_ae hν,
        cellLp_ae (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (fun j => ((legFreq ν (cellPoint3 j):ℂ))⁻¹)] with w e1 e2 e3
      rw [e1,Pi.sub_apply,e2,e3]
      simp only [stepFun]
      have d := (dist_cellIdx3_le (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) w).trans_lt mesh
      rw [← dist_eq_norm]
      exact (hh d).le)
  have u : measureUnivNNReal waveLaw=1 := by simp [measureUnivNNReal]
  rwa [u,NNReal.coe_one,Real.one_rpow,one_mul] at b

/-- **`Π` on the grid**: on fine grids every grid function is within the `L²` distance to
`span{1,Ω⁻¹}`, up to `ε` times its norm, of some `a+bΩ⁻¹` sampled at the grid points. -/
theorem null_grid (hν : 0<ν) {ε : ℝ} (hε : 0<ε) :
    ∃ h₀>0,∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃],2*π/N₁+2*π/N₂+2*π/N₃<h₀ →
      ∀ g : CellGrid N₁ N₂ N₃ → ℂ,∃ a b : ℂ,
        ((N₁*N₂*N₃:ℕ):ℝ)⁻¹*∑ j,‖g j-(a+b*((legFreq ν (cellPoint3 j):ℂ))⁻¹)‖^2 ≤
          2*‖cellLp g-(collisionNull ν hν).starProjection (cellLp g)‖^2+ε*‖cellLp g‖^2 := by
  obtain ⟨K,K0,hK⟩ := null_coef_bound hν
  set ε₁ := Real.sqrt (ε/(2*K^2))
  obtain ⟨h₀,h00,hh⟩ := inv_step_close hν (ε:=ε₁) (by positivity)
  refine ⟨h₀,h00,fun N₁ N₂ N₃ _ _ _ mesh g => ?_⟩
  set r : CellGrid N₁ N₂ N₃ → ℂ := fun j => ((legFreq ν (cellPoint3 j):ℂ))⁻¹
  set F := cellLp g
  set P := (collisionNull ν hν).starProjection F
  have hP : P ∈ collisionNull ν hν := Submodule.starProjection_apply_mem _ F
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.1 hP
  refine ⟨a,b,?_⟩
  set E := nullInv ν hν-cellLp (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) r
  have hX : cellLp (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (fun j => g j-(a+b*r j))=(F-P)+b • E := by
    apply Lp.ext
    filter_upwards [cellLp_ae (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) (fun j => g j-(a+b*r j)),
      Lp.coeFn_add (F-P) (b • E),Lp.coeFn_sub F P,Lp.coeFn_smul b E,
      Lp.coeFn_sub (nullInv ν hν) (cellLp (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) r),
      hab ▸ Lp.coeFn_add (a • nullOne) (b • nullInv ν hν),Lp.coeFn_smul a (nullOne : Lp ℂ 2 waveLaw),
      Lp.coeFn_smul b (nullInv ν hν),nullOne_ae,nullInv_ae hν,cellLp_ae (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) g,
      cellLp_ae (N₁:=N₁) (N₂:=N₂) (N₃:=N₃) r] with w eX e1 e2 e3 e4 e5 e6 e7 e8 e9 eF eR
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,stepFun] at *
    rw [eX,e1,e2,e3,e4,e5,e6,e7,e8,e9,eF,eR]
    simp only [r]; ring
  rw [← cellLp_norm_sq,hX]
  have hb : ‖b‖ ≤ K*‖F‖ := (hK a b).trans (by
    rw [hab]; exact mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) K0.le)
  have hE : ‖E‖ ≤ ε₁ := hh N₁ N₂ N₃ mesh
  have sE : ‖b • E‖ ≤ ‖b‖*ε₁ := by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hE (norm_nonneg _)
  have n1 : ‖(F-P)+b • E‖ ≤ ‖F-P‖+‖b‖*ε₁ := (norm_add_le _ _).trans (add_le_add le_rfl sE)
  have e1 : ε₁^2=ε/(2*K^2) := Real.sq_sqrt (by positivity)
  have bF : (‖b‖*ε₁)^2 ≤ ε/2*‖F‖^2 := by
    rw [mul_pow,e1]
    calc ‖b‖^2*(ε/(2*K^2)) ≤ (K*‖F‖)^2*(ε/(2*K^2)) := by gcongr
      _ = ε/2*‖F‖^2 := by field_simp
  have x0 : 0 ≤ ‖F-P‖ := norm_nonneg _
  have y0 : 0 ≤ ‖b‖*ε₁ := by positivity
  calc ‖(F-P)+b • E‖^2 ≤ (‖F-P‖+‖b‖*ε₁)^2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    _ ≤ 2*‖F-P‖^2+2*(‖b‖*ε₁)^2 := by nlinarith [sq_nonneg (‖F-P‖-‖b‖*ε₁)]
    _ ≤ _ := by linarith

end nullgrid

end
end SlabHeat3D
