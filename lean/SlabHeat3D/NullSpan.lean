import SlabHeat3D.NullAffine
import SlabHeat3D.CollisionGapReduce

/-! # M3, Proposition pr:gap: the null space is `span{1,Ω⁻¹}`

Paper (proof of Proposition pr:gap): "If the form vanishes,
`f_0^♯+f_1^♯=f_2^♯+f_3^♯` almost everywhere on the regular surface, where
`f^♯=Ωf`. … Thus `f^♯=cΩ+d`." Apply this to the real and imaginary parts.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff InnerProductSpace

local notation "H" => Lp ℂ 2 waveLaw

variable {ν : ℝ}

theorem legFreq_cont (ν : ℝ) : Continuous (legFreq ν) :=
  (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)

theorem legFreq_pos (p : 0<ν) (w : SlabWave) : 0<legFreq ν w := bare_frequency_pos p (0,w)

theorem legDefect_sum (Q : SlabWave → ℝ) (k : FreeWaves) :
    legDefect Q k=∑ i,waveSign (collisionSigns i)*Q (collisionWaves k i) := by
  simp only [Fin.sum_univ_four,collisionWaves,collisionSigns,waveSign,Matrix.cons_val,legDefect]
  simp
  ring

theorem part_difference (L : ℂ →L[ℝ] ℝ) (f : SlabWave → ℂ) (k : FreeWaves) :
    L (collisionDifference ν f k)=legDefect (fun w => legFreq ν w*L (f w)) k := by
  rw [legDefect_sum,collisionDifference,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (waveSign (collisionSigns i):ℂ)*bareFrequency ν (0,collisionWaves k i)*
      f (collisionWaves k i)=(waveSign (collisionSigns i)*legFreq ν (collisionWaves k i)) •
      f (collisionWaves k i) by rw [Complex.real_smul]; push_cast; rfl,map_smul,smul_eq_mul]
  ring

/-- **One real part of a null vector is `c+dΩ⁻¹`.** -/
theorem part_affine (p : 0<ν) (L : ℂ →L[ℝ] ℝ) {f : H} (hf : bareCollisionOperator ν p f=0) :
    ∃ c d : ℝ,∀ᵐ w ∂waveLaw,L (f w)=c+d*(legFreq ν w)⁻¹ := by
  have hd := null_difference p hf
  set g := (Lp.aestronglyMeasurable f).mk
  have hg : (f : SlabWave → ℂ) =ᵐ[waveLaw] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  set F₀ : SlabWave → ℝ := fun w => legFreq ν w*L (f w)
  set G : SlabWave → ℝ := fun w => legFreq ν w*L (g w)
  have FG : F₀ =ᵐ[waveLaw] G := hg.mono fun w h => by simp only [F₀,G,h]
  have n0 : ∀ᵐ k ∂(regularResonance ν p : Measure FreeWaves),legDefect F₀ k=0 :=
    hd.mono fun k h => by rw [←part_difference,h,map_zero]
  have Gm : StronglyMeasurable G :=
    (legFreq_cont ν).stronglyMeasurable.mul
      (L.continuous.comp_stronglyMeasurable (Lp.aestronglyMeasurable f).stronglyMeasurable_mk)
  have Gi : Integrable G waveLaw := by
    have i1 : Integrable (fun w => L (g w)) waveLaw :=
      (L.integrable_comp (((Lp.memLp f).integrable one_le_two).congr hg))
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (legFreq_cont ν).continuousOn
    exact i1.bdd_mul (legFreq_cont ν).aestronglyMeasurable
      (Eventually.of_forall fun w => hC w (mem_univ w))
  obtain ⟨c,d,h⟩ := null_affine p Gi Gm (defect_ae_of_eq p FG n0)
  refine ⟨c,d,?_⟩
  filter_upwards [h,hg] with w hw e
  have q := (legFreq_pos p w).ne'
  simp only [G] at hw
  rw [e]
  have : L (g w)=(legFreq ν w)⁻¹*(legFreq ν w*L (g w)) := by field_simp
  rw [this,hw]
  field_simp

theorem invFreq_cont (p : 0<ν) : Continuous (fun w => ((legFreq ν w:ℂ))⁻¹) :=
  (Complex.continuous_ofReal.comp (legFreq_cont ν)).inv₀ fun w => by
    simpa using (legFreq_pos p w).ne'

/-- The two null vectors `χ₁=1`, `χ₂=Ω⁻¹`. -/
def nullOne : H := (memLp_wave (f:=fun _ => (1:ℂ)) continuous_const).toLp _

def nullInv (ν : ℝ) (p : 0<ν) : H :=
  (memLp_wave (invFreq_cont p)).toLp _

/-- `𝒩=span{χ₁,χ₂}`. -/
def collisionNull (ν : ℝ) (p : 0<ν) : Submodule ℂ H := Submodule.span ℂ {nullOne,nullInv ν p}

/-- **pr:gap, null space: every null vector lies in `span{1,Ω⁻¹}`.** -/
theorem null_mem_span (p : 0<ν) {f : H} (hf : bareCollisionOperator ν p f=0) :
    f ∈ collisionNull ν p := by
  obtain ⟨c₁,d₁,h₁⟩ := part_affine p Complex.reCLM hf
  obtain ⟨c₂,d₂,h₂⟩ := part_affine p Complex.imCLM hf
  have e : f=((c₁:ℂ)+c₂*Complex.I) • nullOne+((d₁:ℂ)+d₂*Complex.I) • nullInv ν p := by
    refine Lp.ext ?_
    filter_upwards [h₁,h₂,Lp.coeFn_add (((c₁:ℂ)+c₂*Complex.I) • (nullOne : H))
      (((d₁:ℂ)+d₂*Complex.I) • nullInv ν p),Lp.coeFn_smul ((c₁:ℂ)+c₂*Complex.I) (nullOne : H),
      Lp.coeFn_smul ((d₁:ℂ)+d₂*Complex.I) (nullInv ν p),(memLp_wave (f:=fun _ => (1:ℂ)) continuous_const).coeFn_toLp,
      (memLp_wave (invFreq_cont p)).coeFn_toLp]
      with w a b s t u o v
    simp only [Complex.reCLM_apply,Complex.imCLM_apply] at a b
    rw [s,Pi.add_apply,t,u,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    simp only [nullOne,nullInv] at o v ⊢
    rw [o,v]
    apply Complex.ext <;> simp [a,b]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- **pr:gap: the null space is exactly `span{1,Ω⁻¹}`.** -/
theorem collision_null_eq (p : 0<ν) :
    LinearMap.ker (bareCollisionOperator ν p : H →ₗ[ℂ] H)=collisionNull ν p := by
  apply le_antisymm
  · intro f hf; exact null_mem_span p hf
  · rw [collisionNull,Submodule.span_le]
    rintro _ (rfl|rfl)
    · exact collision_null_one p _
    · exact collision_null_inv p (memLp_wave (invFreq_cont p))

/-- **Proposition pr:gap: the gap on `𝒩^⊥`.** -/
theorem collision_gap (p : 0<ν) :
    ∃ δ,0<δ ∧ ∀ f ∈ (collisionNull ν p)ᗮ,δ*‖f‖^2 ≤ RCLike.re ⟪bareCollisionOperator ν p f,f⟫_ℂ :=
  collision_gap_of_null p _ fun _ hf => null_mem_span p hf

instance collisionNull_finite (p : 0<ν) : FiniteDimensional ℂ (collisionNull ν p) :=
  FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

/-- **pr:gap as used in le:return-positive**: the form controls the distance
to `span{1,Ω⁻¹}`. -/
theorem collision_gap_distance (p : 0<ν) :
    ∃ δ,0<δ ∧ ∀ f : H,δ*‖f-(collisionNull ν p).starProjection f‖^2 ≤
      RCLike.re ⟪bareCollisionOperator ν p f,f⟫_ℂ := by
  obtain ⟨δ,δ0,hδ⟩ := collision_gap p
  refine ⟨δ,δ0,fun f => ?_⟩
  set P := (collisionNull ν p).starProjection f
  have hP : P ∈ collisionNull ν p := Submodule.starProjection_apply_mem _ f
  have hperp : f-P ∈ (collisionNull ν p)ᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have AP : bareCollisionOperator ν p P=0 := by
    have := (collision_null_eq p).symm ▸ hP
    simpa using this
  have sa := (bare_collision_isPositive p).isSelfAdjoint
  have e : ⟪bareCollisionOperator ν p f,f⟫_ℂ=⟪bareCollisionOperator ν p (f-P),f-P⟫_ℂ := by
    have h1 : bareCollisionOperator ν p f=bareCollisionOperator ν p (f-P) := by
      rw [map_sub,AP,sub_zero]
    rw [h1,inner_sub_right]
    have : ⟪bareCollisionOperator ν p (f-P),P⟫_ℂ=0 := by
      have h := sa.isSymmetric (f-P) P
      change ⟪bareCollisionOperator ν p (f-P),P⟫_ℂ=⟪f-P,bareCollisionOperator ν p P⟫_ℂ at h
      rw [h,AP,inner_zero_right]
    rw [this,sub_zero]
  rw [e]; exact hδ _ hperp

end
end SlabHeat3D
