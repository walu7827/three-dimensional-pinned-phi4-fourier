import SlabHeat3D.LocalRecordLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
abbrev FreeWaves := SlabWave × SlabWave × SlabWave

def freeLaw : Measure FreeWaves := waveLaw.prod (waveLaw.prod waveLaw)

instance free_probability : IsProbabilityMeasure freeLaw := by unfold freeLaw; infer_instance

def lastWave (k : FreeWaves) : SlabWave := -(k.1+(k.2.1+k.2.2))

def closedWaves (k : FreeWaves) : Fin 4 → SlabWave := ![k.1,k.2.1,k.2.2,lastWave k]

theorem closed_wave_sum (k : FreeWaves) : ∑ i,closedWaves k i=0 := by
  simp [Fin.sum_univ_four,closedWaves,lastWave,add_assoc]

@[fun_prop] theorem last_wave_cont : Continuous lastWave := by unfold lastWave; fun_prop

/-- Even the dependent fourth wave has normalized Haar marginal. -/
theorem last_wave_law : MeasurePreserving lastWave freeLaw waveLaw := by
  have h (v : SlabWave) : MeasurePreserving (fun x => -(x+v)) waveLaw waveLaw := by
    apply reverse_wave_law.comp
    have t (x : WaveCircle) : MeasurePreserving (fun y => y+x) waveHaar waveHaar := by
      unfold waveHaar
      exact measurePreserving_add_right _ _
    exact (t v.1).prod ((t v.2.1).prod (t v.2.2))
  refine ⟨last_wave_cont.measurable,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply last_wave_cont.measurable hs,freeLaw,
    Measure.prod_apply_symm (last_wave_cont.measurable hs)]
  have e (v : SlabWave × SlabWave) :
      waveLaw ((fun x => (x,v)) ⁻¹' (lastWave ⁻¹' s))=waveLaw s := by
    have p := h (v.1+v.2)
    exact p.measure_preimage hs.nullMeasurableSet
  simp_rw [e]
  simp

theorem closed_ae {p : SlabWave → Prop} (h : ∀ᵐ x ∂waveLaw,p x) :
    ∀ᵐ k ∂freeLaw,∀ i,p (closedWaves k i) := by
  have t : ∀ᵐ x ∂waveLaw.prod waveLaw,p x.1 ∧ p x.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  have a : ∀ᵐ k ∂freeLaw,p k.1 ∧ p k.2.1 ∧ p k.2.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae t)
  filter_upwards [a,last_wave_law.quasiMeasurePreserving.ae h] with k b d
  intro i
  fin_cases i
  · exact b.1
  · exact b.2.1
  · exact b.2.2
  · exact d

end
end SlabHeat3D
