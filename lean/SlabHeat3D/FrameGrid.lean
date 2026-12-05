import SlabHeat3D.FrameCell
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)

abbrev FrameSpace := WaveCircle × ℝ × ℝ × ℝ

def frameLaw : Measure FrameSpace :=
  waveHaar.prod (cellLaw.prod (cellLaw.prod cellLaw))

instance frame_probability : IsProbabilityMeasure frameLaw := by unfold frameLaw; infer_instance

def framePoint (q : FrameSpace) : PacketPoint :=
  (q.2.1,q.1,unitAngle q.2.2.1,unitAngle q.2.2.2)

def cellWave (M : ℕ) [NeZero M] (x : ℝ) : ZMod M :=
  ZMod.finEquiv M (cellIndex M x)

def cellFace (M : ℕ) [NeZero M] (q : FrameSpace) : Face M :=
  (cellWave M q.2.2.1,cellWave M q.2.2.2)

def frameAddress (n M : ℕ) [NeZero M] (q : FrameSpace) : Fin (n+1) × Face M :=
  (cellIndex (n+1) q.2.1,cellFace M q)

theorem cell_wave_measurable : Measurable (cellWave M) :=
  (Measurable.of_discrete (f:=ZMod.finEquiv M)).comp cell_index_measurable

theorem frame_address_measurable : Measurable (frameAddress n M) :=
  (cell_index_measurable.comp measurable_snd.fst).prodMk
    ((cell_wave_measurable.comp measurable_snd.snd.fst).prodMk
      (cell_wave_measurable.comp measurable_snd.snd.snd))

theorem cell_wave_volume (p : ZMod M) :
    cellLaw {x | cellWave M x=p}=ENNReal.ofReal (1/(M:ℝ)) := by
  have e : {x | cellWave M x=p}={x | cellIndex M x=(ZMod.finEquiv M).symm p} := by
    ext x
    exact (ZMod.finEquiv M).toEquiv.apply_eq_iff_eq_symm_apply
  rw [e,cell_fibre_volume]

theorem frame_address_volume (i : N × Face M) :
    frameLaw.real {q | frameAddress n M q=i}=1/slabVolume n M := by
  have e : {q | frameAddress n M q=i}=
      (Set.univ : Set WaveCircle) ×ˢ ({x | cellIndex (n+1) x=i.1} ×ˢ
        ({y | cellWave M y=i.2.1} ×ˢ {z | cellWave M z=i.2.2})) := by
    ext q
    simp [frameAddress,cellFace,Prod.ext_iff]
  rw [Measure.real_def,e,frameLaw,Measure.prod_prod,measure_univ,one_mul,Measure.prod_prod,
    Measure.prod_prod,cell_fibre_volume,cell_wave_volume,cell_wave_volume]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤1/((n:ℝ)+1)),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤1/M),slabVolume,area,Nat.cast_add,Nat.cast_one]
  simp only [one_div,mul_inv,sq]

end
end SlabHeat3D
