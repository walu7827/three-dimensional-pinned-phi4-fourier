import SlabHeat3D.NullBase

/-! # M3, pr:gap null space: a global representative

Paper (proof of Proposition pr:gap): "We first show that `f^♯` has a smooth
representative … Such patches cover the first-leg torus." Local
differentiable representatives agree on overlaps, since they are
continuous and agree almost everywhere; they patch to one continuous `G`,
differentiable in every angular chart, with `F=G` almost everywhere.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Topology Real ContDiff

open private wave_fundamental Fundamental from SlabHeat3D.CollisionAngularVolume

variable {ν : ℝ}

theorem wave_open (c : SlabWave) : IsOpenMap (fun t : RealTriple => c+torusAngles t) :=
  (wave_fundamental c).1

theorem add_triple_law (y₀ : RealTriple) :
    MeasurePreserving (fun y : RealTriple => y₀+y) volume volume := by
  have a := measurePreserving_add_left (volume : Measure ℝ) y₀.1
  have b := measurePreserving_add_left (volume : Measure ℝ) y₀.2.1
  have c := measurePreserving_add_left (volume : Measure ℝ) y₀.2.2
  exact a.prod (b.prod c)

theorem continuousAt_of_open_lift {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} (hf : IsOpenMap f) {g : Y → Z} {x : X}
    (h : ContinuousAt (g ∘ f) x) : ContinuousAt g (f x) := by
  rw [ContinuousAt,Filter.tendsto_def]
  intro V hV
  have a := h.preimage_mem_nhds hV
  exact mem_of_superset (hf.image_mem_nhds a) (by rintro _ ⟨y,hy,rfl⟩; exact hy)

/-- **A global continuous representative, differentiable in every angular chart.** -/
theorem global_rep (p : 0<ν) {F : SlabWave → ℝ} (hF : Integrable F waveLaw)
    (hFm : StronglyMeasurable F)
    (hnull : ∀ᵐ w ∂(regularResonance ν p : Measure FreeWaves),
      F w.1+F w.2.1-F w.2.2-F (w.1+w.2.1-w.2.2)=0) :
    ∃ G : SlabWave → ℝ,Continuous G ∧
      (∀ c : SlabWave,DifferentiableAt ℝ (fun t => G (c+torusAngles t)) 0) ∧
      F =ᵐ[waveLaw] G := by
  choose U hU hUo H hH hae using local_rep p hF hFm hnull
  let G : SlabWave → ℝ := fun w => H w 0
  have key (c : SlabWave) (x : RealTriple) (hx : x ∈ U c) : G (c+torusAngles x)=H c x := by
    set w := c+torusAngles x
    set V := U w ∩ (fun t => x+t) ⁻¹' U c
    have hVo : IsOpen V := (hUo w).inter ((hUo c).preimage (continuous_const.add continuous_id))
    have h0 : (0:RealTriple) ∈ V := ⟨mem_of_mem_nhds (hU w),by simpa using hx⟩
    have c1 : ContinuousOn (H w) V := (hH w).continuousOn.mono inter_subset_left
    have c2 : ContinuousOn (fun t => H c (x+t)) V :=
      (hH c).continuousOn.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ht.2)
    have m := (add_triple_law x).restrict_preimage (s:=U c) (hUo c).measurableSet
    have a₂ : ∀ᵐ t ∂(volume.restrict ((fun t => x+t) ⁻¹' U c)),F (c+torusAngles (x+t))=H c (x+t) :=
      m.quasiMeasurePreserving.ae (hae c)
    have a₁ := hae w
    have e : H w =ᵐ[volume.restrict V] fun t => H c (x+t) := by
      have b₁ := ae_restrict_of_ae_restrict_of_subset (show V ⊆ U w from inter_subset_left) a₁
      have b₂ := ae_restrict_of_ae_restrict_of_subset
        (show V ⊆ (fun t => x+t) ⁻¹' U c from inter_subset_right) a₂
      filter_upwards [b₁,b₂] with t h₁ h₂
      rw [←h₁,←h₂,torusAngles_add,add_assoc]
    have := Measure.eqOn_open_of_ae_eq e hVo c1 c2 h0
    simpa only [add_zero] using this
  have diff (c : SlabWave) : DifferentiableAt ℝ (fun t => G (c+torusAngles t)) 0 := by
    have d := (hH c).differentiableAt (hU c)
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [hU c] with x hx
    exact key c x hx
  have cont : Continuous G := by
    refine continuous_iff_continuousAt.2 fun c => ?_
    have := continuousAt_of_open_lift (g:=G) (wave_open c) (diff c).continuousAt
    simpa [show c+torusAngles (0:RealTriple)=c by simp [torusAngles]] using this
  refine ⟨G,cont,diff,?_⟩
  have loc : ∀ᵐ x : RealTriple ∂volume,F (torusAngles x)=G (torusAngles x) := by
    rw [ae_iff]
    refine measure_null_of_locally_null _ fun x₀ _ => ?_
    set c := torusAngles x₀
    have hn : ∀ᵐ t : RealTriple ∂volume,t ∈ U c → F (c+torusAngles t)=G (c+torusAngles t) := by
      have := (ae_restrict_iff' (hUo c).measurableSet).1 (hae c)
      filter_upwards [this] with t ht htU
      rw [ht htU,key c t htU]
    have hn' : ∀ᵐ x : RealTriple ∂volume,x-x₀ ∈ U c → F (torusAngles x)=G (torusAngles x) := by
      have := (sub_triple_law x₀).quasiMeasurePreserving.ae hn
      filter_upwards [this] with x hx h
      have e := hx h
      rwa [←torusAngles_add,add_sub_cancel] at e
    refine ⟨{x | ¬F (torusAngles x)=G (torusAngles x)} ∩ (fun x => x-x₀) ⁻¹' U c,
      inter_mem_nhdsWithin _ ((continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa using hU c)),?_⟩
    rw [ae_iff] at hn'
    refine measure_mono_null (fun x hx => ?_) hn'
    simp only [mem_setOf_eq,Classical.not_imp]
    exact ⟨hx.2,hx.1⟩
  obtain ⟨B,-,-,m⟩ := wave_box 0
  have Sm : MeasurableSet {w | ¬F w=G w} :=
    (measurableSet_eq_fun hFm.measurable cont.measurable).compl
  have z := m.measure_preimage Sm.nullMeasurableSet
  have z' : (volume.restrict B) ((fun t => 0+torusAngles t) ⁻¹' {w | ¬F w=G w})=0 := by
    rw [ae_iff] at loc
    refine le_antisymm ((Measure.restrict_le_self _).trans (le_of_eq ?_)) (zero_le _)
    simpa only [zero_add] using loc
  rw [z'] at z
  rw [EventuallyEq,ae_iff]
  have := z.symm
  rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at this
  rcases this with h|h
  · exact absurd h (pow_ne_zero _ (by simp [Real.pi_pos]))
  · exact h

end
end SlabHeat3D
