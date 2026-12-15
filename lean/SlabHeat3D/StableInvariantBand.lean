import SlabHeat3D.CollisionPositive

/-! # M3, the proof of (stable): the interior band sees the invariants

Paper (technical.tex, end of the proof of (stable)): "For nonzero smooth
`ψ` supported in `(-1,1)` the two interior cutoffs give the multiplier
`ψ(-2cos k₁)²` … This multiplier is bounded below in norm on the unit
sphere of the two-dimensional invariant space, since its basis functions
are independent on any open set."

`k₁` is the normal angle. The transverse angles move `Ω` while the
cutoff only sees `k₁`, which gives the independence; finite dimensionality
gives the lower bound. Smoothness of `ψ` is not needed here, only
continuity.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
open scoped Real
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
local notation "H" => Lp ℂ 2 waveLaw

variable {ν : ℝ}

theorem wave_cos_angle (x : ℝ) : (fourier 1 (x:WaveCircle)).re=Real.cos x := by
  have h : fourier 1 (x:WaveCircle)=Complex.exp ((x:ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have p : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [h,Complex.exp_ofReal_mul_I_re]

theorem memLp_of_continuous {f : SlabWave → ℂ} (hf : Continuous f) : MemLp f 2 waveLaw := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

/-- The cutoff `ψ(-2cos k₁)²`. -/
def bandCut (ψ : ℝ → ℝ) (k : SlabWave) : ℂ := ((ψ (-2*(fourier 1 k.1).re))^2:ℝ)

/-- The cut invariant `ψ(-2cos k₁)²(a+bΩ⁻¹)`. -/
def bandInv (ν : ℝ) (ψ : ℝ → ℝ) (a b : ℂ) (k : SlabWave) : ℂ :=
  bandCut ψ k*(a+b*((bareFrequency ν (0,k):ℂ))⁻¹)

theorem bandCut_cont {ψ : ℝ → ℝ} (hψ : Continuous ψ) : Continuous (bandCut ψ) := by
  unfold bandCut; fun_prop

/-- The two cut invariants are independent. -/
theorem band_invariants_indep (p : 0<ν) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (supp : tsupport ψ ⊆ Ioo (-1) 1) (nz : ψ ≠ 0) {a b : ℂ}
    (h : ∀ k,a*bandCut ψ k+b*(bandCut ψ k*((bareFrequency ν (0,k):ℂ))⁻¹)=0) : a=0 ∧ b=0 := by
  obtain ⟨t,ht⟩ : ∃ t,ψ t ≠ 0 := by
    by_contra c; push_neg at c; exact nz (funext c)
  have tI : t ∈ Ioo (-1:ℝ) 1 := supp (subset_tsupport _ ht)
  set θ := Real.arccos (-t/2)
  have cθ : -2*Real.cos θ=t := by
    rw [Real.cos_arccos (by linarith [tI.1,tI.2]) (by linarith [tI.1,tI.2])]; ring
  -- two transverse points
  let k0 : SlabWave := ((θ:WaveCircle),((0:ℝ):WaveCircle),((0:ℝ):WaveCircle))
  let k1 : SlabWave := ((θ:WaveCircle),((π:ℝ):WaveCircle),((0:ℝ):WaveCircle))
  have cut (k : SlabWave) (hk : k.1=(θ:WaveCircle)) : bandCut ψ k ≠ 0 := by
    simp only [bandCut,hk,wave_cos_angle,cθ]
    exact_mod_cast pow_ne_zero 2 ht
  have om (k : SlabWave) (hk : k.1=(θ:WaveCircle)) :
      a+b*((bareFrequency ν (0,k):ℂ))⁻¹=0 := by
    have : bandCut ψ k*(a+b*((bareFrequency ν (0,k):ℂ))⁻¹)=0 := by rw [← h k]; ring
    exact (mul_eq_zero.1 this).resolve_left (cut k hk)
  have e0 := om k0 rfl
  have e1 := om k1 rfl
  have f0 : bareFrequency ν (0,k0)^2=ν^2+0+(4-2-2)+2-2*Real.cos θ := by
    rw [bare_frequency_square p]
    simp only [k0,limitingNormalMass,wave_cos_angle,Real.cos_zero,Real.cos_pi]; ring
  have f1 : bareFrequency ν (0,k1)^2=ν^2+0+(4+2-2)+2-2*Real.cos θ := by
    rw [bare_frequency_square p]
    simp only [k1,limitingNormalMass,wave_cos_angle,Real.cos_zero,Real.cos_pi]; ring
  have p0 := bare_frequency_pos p (0,k0)
  have p1 := bare_frequency_pos p (0,k1)
  have ne : bareFrequency ν (0,k0) ≠ bareFrequency ν (0,k1) := by
    intro q; rw [q] at f0; linarith
  have bz : b=0 := by
    have d : b*(((bareFrequency ν (0,k0):ℂ))⁻¹-((bareFrequency ν (0,k1):ℂ))⁻¹)=0 := by
      linear_combination e0-e1
    rcases mul_eq_zero.1 d with h|h
    · exact h
    · exfalso
      have : ((bareFrequency ν (0,k0):ℂ))⁻¹=((bareFrequency ν (0,k1):ℂ))⁻¹ := sub_eq_zero.1 h
      exact ne (by exact_mod_cast inv_injective this)
  refine ⟨?_,bz⟩
  rw [bz,zero_mul,add_zero] at e0; exact e0

/-- **The interior band is bounded below on the invariant space.** -/
theorem band_invariants_lower (p : 0<ν) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (supp : tsupport ψ ⊆ Ioo (-1) 1) (nz : ψ ≠ 0) :
    ∃ c,0<c ∧ ∀ a b : ℂ,∀ hm : MemLp (bandInv ν ψ a b) 2 waveLaw,c*‖(a,b)‖ ≤ ‖hm.toLp _‖ := by
  have oc : Continuous (fun k : SlabWave => bareFrequency ν (0,k)) := by
    unfold bareFrequency limitingNormalMass; fun_prop
  have gc : Continuous (fun k : SlabWave => ((bareFrequency ν (0,k):ℂ))⁻¹) :=
    (Complex.continuous_ofReal.comp oc).inv₀
      fun k => Complex.ofReal_ne_zero.2 (bare_frequency_pos p (0,k)).ne'
  set U : H := (memLp_of_continuous (bandCut_cont hψ)).toLp _
  set V : H := (memLp_of_continuous ((bandCut_cont hψ).mul gc)).toLp _
  let L : (ℂ × ℂ) →ₗ[ℂ] H := (LinearMap.fst ℂ ℂ ℂ).smulRight U+(LinearMap.snd ℂ ℂ ℂ).smulRight V
  have Lapp (x : ℂ × ℂ) : L x=x.1 • U+x.2 • V := rfl
  haveI : Measure.IsOpenPosMeasure waveLaw := by unfold waveLaw waveHaar; infer_instance
  have ker : LinearMap.ker L=⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a,b⟩ hx
    rw [Lapp] at hx
    have ae : (fun k => a*bandCut ψ k+b*(bandCut ψ k*((bareFrequency ν (0,k):ℂ))⁻¹)) =ᵐ[waveLaw] 0 := by
      have h1 := Lp.coeFn_add (a • U) (b • V)
      have h2 := Lp.coeFn_smul a U
      have h3 := Lp.coeFn_smul b V
      have h4 := (memLp_of_continuous (bandCut_cont hψ)).coeFn_toLp
      have h5 := (memLp_of_continuous ((bandCut_cont hψ).mul gc)).coeFn_toLp
      have h0 : ((a • U+b • V : H) : SlabWave → ℂ) =ᵐ[waveLaw] 0 := by rw [hx]; exact Lp.coeFn_zero _ _ _
      filter_upwards [h0,h1,h2,h3,h4,h5] with k e0 e1 e2 e3 e4 e5
      rw [← e0,e1,Pi.add_apply,e2,e3,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,e4,e5]
      rfl
    have ev := Measure.eq_of_ae_eq ae
      ((continuous_const.mul (bandCut_cont hψ)).add (continuous_const.mul ((bandCut_cont hψ).mul gc)))
      continuous_zero
    obtain ⟨ha,hb⟩ := band_invariants_indep p hψ supp nz (fun k => congrFun ev k)
    simp [ha,hb]
  obtain ⟨K,Kp,hK⟩ := L.exists_antilipschitzWith ker
  refine ⟨(K:ℝ)⁻¹,inv_pos.2 Kp,fun a b hm => ?_⟩
  have d := hK.le_mul_dist (a,b) 0
  rw [map_zero,dist_zero_right,dist_zero_right] at d
  have eq : L (a,b)=hm.toLp _ := by
    rw [Lapp]
    refine Lp.ext_iff.2 ?_
    have h1 := Lp.coeFn_add (a • U) (b • V)
    have h2 := Lp.coeFn_smul a U
    have h3 := Lp.coeFn_smul b V
    have h4 := (memLp_of_continuous (bandCut_cont hψ)).coeFn_toLp
    have h5 := (memLp_of_continuous ((bandCut_cont hψ).mul gc)).coeFn_toLp
    have h6 := hm.coeFn_toLp
    filter_upwards [h1,h2,h3,h4,h5,h6] with k e1 e2 e3 e4 e5 e6
    rw [e1,Pi.add_apply,e2,e3,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,e4,e5,e6]
    simp only [bandInv,Pi.mul_apply]; ring
  rw [← eq]
  rw [inv_mul_le_iff₀ (by exact_mod_cast Kp)]
  exact d

end
end SlabHeat3D
