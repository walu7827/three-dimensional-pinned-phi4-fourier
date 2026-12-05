import SlabHeat3D.ReflectedBathGreen
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

local notation "P(" t ")" => Measure.prod W(t) ρ
local notation "Z(" t ")" => Lp ℂ 2 P(t)
local notation "Y(" t ")" => Lp H 2 W(t)

private def slices (f : Z(T)) : Y(T) := (ray_section_mem (Lp.memLp f)).toLp _

private theorem slices_ae (f : Z(T)) :
    ∀ᵐ t ∂W(T),⇑(slices f t) =ᵐ[ρ] fun x => f (t,x) := by
  filter_upwards [(ray_section_mem (Lp.memLp f)).coeFn_toLp,ray_section_ae (Lp.memLp f)]
    with t e h
  unfold slices
  rw [e]
  exact h

private def sliceMap (T : ℝ) : Z(T) →ₗᵢ[ℂ] Y(T) where
  toFun := slices
  norm_map' := by
    intro f
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have m := Lp.memLp f
    have a := ray_section_square f (EventuallyEq.refl _ _)
    have b := integral_prod _ ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m)
    refine Eq.trans ?_ (a.trans b).symm
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [slices_ae f] with t h
    rw [real_inner_self_eq_norm_sq]
    exact ray_section_square _ h
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [slices_ae (f+g),slices_ae f,slices_ae g,Lp.coeFn_add (slices f) (slices g),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g)] with t w u v e k
    rw [e,Pi.add_apply]
    apply Lp.ext
    filter_upwards [w,u,v,k,Lp.coeFn_add (slices f t) (slices g t)] with x a b c d l
    rw [a,d,l,Pi.add_apply,Pi.add_apply,b,c]
  map_smul' := by
    intro r f
    apply Lp.ext
    filter_upwards [slices_ae (r • f),slices_ae f,Lp.coeFn_smul r (slices f),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul r f)] with t w u e k
    simp only [RingHom.id_apply,e,Pi.smul_apply]
    apply Lp.ext
    filter_upwards [w,u,k,Lp.coeFn_smul r (slices f t)] with x a b d l
    rw [a,d,l,Pi.smul_apply,Pi.smul_apply,b]

private theorem slice_onto (T : ℝ) : Function.Surjective (sliceMap T) := by
  change ∀ y : Y(T),y ∈ Set.range (sliceMap T)
  apply Lp.induction (by norm_num) (fun y => y ∈ Set.range (sliceMap T))
  · intro c s hs hs'
    let f := (Prod.fst ⁻¹' s : Set (ℝ × PacketPoint)).indicator (fun q => c q.2)
    have m : MemLp f 2 P(T) := ((Lp.memLp c).comp_snd W(T)).indicator (measurable_fst hs)
    refine ⟨m.toLp _,?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    change slices _=_
    apply Lp.ext
    filter_upwards [slices_ae (m.toLp _),Measure.ae_ae_of_ae_prod m.coeFn_toLp,
      (indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hs'.ne) (c:=c))] with t u v w
    rw [w]
    apply Lp.ext
    refine (u.trans v).trans ?_
    by_cases h : t ∈ s
    · simp [f,h]
    · simpa [f,h] using (Lp.coeFn_zero ℂ 2 ρ).symm
  · rintro _ _ _ _ _ ⟨f,h⟩ ⟨g,k⟩
    exact ⟨f+g,by rw [map_add,h,k]⟩
  · exact (sliceMap T).isometry.isClosedEmbedding.isClosed_range

/-- A jointly measurable representative of the very same A₃ h used in
the bulk Duhamel equation. This is necessary before tracing along rays. -/
def RepresentsCollision (p : 0<ν) (h : ParityTimeSpace T) (F : ℝ × PacketPoint → ℂ) : Prop :=
  Measurable F ∧ Integrable F P(T) ∧
    ∀ᵐ b ∂W(T), (fun x => F (b,x)) =ᵐ[ρ] ⇑(jointCollision p (h b))

theorem collision_field_exists (p : 0<ν) (h : ParityTimeSpace T) :
    ∃ F,RepresentsCollision p h F := by
  have m := ((Lp.memLp h).continuousLinearMap_comp slabParity.subtypeL).continuousLinearMap_comp
    (jointCollision p)
  obtain ⟨f,e⟩ := slice_onto T (m.toLp _)
  refine ⟨⇑f,(Lp.stronglyMeasurable f).measurable,(Lp.memLp f).integrable (by norm_num),?_⟩
  change slices f=_ at e
  filter_upwards [slices_ae f,m.coeFn_toLp] with b a k
  rw [e,k] at a
  exact a.symm

end
end SlabHeat3D
