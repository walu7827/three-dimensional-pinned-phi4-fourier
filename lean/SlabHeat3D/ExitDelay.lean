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

local notation "V(" t ")" => Measure.prod W(t) waveLaw

/-- Insert a source at b. Translation carries the remaining time window
onto (b,T]. The outgoing wave and its measure are unchanged. -/
theorem exit_delay_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℝ} (hb : 0≤b) {F : ℝ × SlabWave → E} (i : Integrable F V(T-b)) :
    let G := fun q : ℝ × SlabWave => if b<q.1 then F (q.1-b,q.2) else 0
    Integrable G V(T) ∧ (∫ q,G q ∂V(T))=∫ q,F q ∂V(T-b) := by
  let S : Set (ℝ × SlabWave) := Prod.fst ⁻¹' Ioi b
  have ms : MeasurableSet S := measurable_fst measurableSet_Ioi
  have h : (fun t : ℝ => t-b) ⁻¹' Ioc 0 (T-b)=Ioc b T := by
    ext t
    simp only [mem_preimage,mem_Ioc,sub_pos,sub_le_sub_iff_right]
  have a := (measurePreserving_sub_right volume b).restrict_preimage
    (measurableSet_Ioc (a:=0) (b:=T-b))
  rw [h] at a
  have v : Measure.restrict V(T) S=Measure.prod (volume.restrict (Ioc b T)) waveLaw := by
    have t : Ioc 0 T ∩ Ioi b=Ioc b T := by
      ext x
      simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
      exact ⟨fun u => ⟨u.2,u.1.2⟩,fun u => ⟨⟨hb.trans_lt u.1,u.2⟩,u.1⟩⟩
    have e : S=Ioi b ×ˢ (univ : Set SlabWave) := by ext; simp [S]
    rw [e,←Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict measurableSet_Ioi,
      inter_comm,t]
  have law : MeasurePreserving (fun q : ℝ × SlabWave => (q.1-b,q.2))
      (Measure.restrict V(T) S) V(T-b) := by
    rw [v]
    exact a.prod (MeasurePreserving.id _)
  let L := fun q : ℝ × SlabWave => F (q.1-b,q.2)
  have e : (fun q : ℝ × SlabWave => if b<q.1 then F (q.1-b,q.2) else 0)=S.indicator L := by
    funext q
    by_cases u : b<q.1 <;> simp [S,L,u]
  dsimp only
  rw [e,integrable_indicator_iff ms,integral_indicator ms]
  exact ⟨law.integrable_comp_of_integrable i,law.hasLaw.integral_comp i.aestronglyMeasurable⟩

end
end SlabHeat3D
