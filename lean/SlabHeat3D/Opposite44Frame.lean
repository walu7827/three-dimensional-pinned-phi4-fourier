import SlabHeat3D.Opposite44Point
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Ω" => PacketIndex n M × WaveCircle

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def sample44 (f : ℝ × Ω → ℝ) (a : ℝ) (q : FrameSpace) :=
  ∑ s : Bool,f (a,frameLabel n M q s)

abbrev frameOverlap44 (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)
    (K : Root) (u : Fin (n+1) → ℂ)  :=
  sample44 (n:=n) (M:=M) (fun z => overlapRead44 L R F K ((n:ℝ)*z.1) u z.2)

theorem opposite44_continuous (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)
    (K : Root) (u : Fin (n+1) → ℂ) :
    Continuous (fun z : ℝ × Ω => overlapRead44 L R F K (n*z.1) u z.2) := by
  have read {δ : Type} [Fintype δ] (P : δ → SlabMode) {v : ℝ × Ω → J → ℂ}
      (c : Continuous v) (i : J) : Continuous (fun z => modeRead44 P (v z) i) := by
    unfold modeRead44
    apply continuous_finset_sum
    intro j _
    exact continuous_const.mul ((continuous_apply j).comp c)
  have t : Continuous (fun z : ℝ × Ω => (n:ℝ)*z.1) := continuous_const.mul continuous_fst
  have c : Continuous (fun z : ℝ × Ω => slabPacket u z.2) :=
    continuous_pi fun i => (packet_continuous u i).comp continuous_snd
  have a := continuous_pi (slab_evolution_cont K t (continuous_pi (read F c)))
  have b := continuous_pi (slab_evolution_cont K t c)
  unfold overlapRead44 overlap44
  apply continuous_finset_sum
  intro i _
  exact (read L a i).norm.mul (read R b i).norm

theorem opposite44_sample {f : ℝ × Ω → ℝ} (c : Continuous f) :
    Measurable (fun z : ℝ × FrameSpace => sample44 f z.1 z.2) := by
  unfold sample44
  apply Finset.measurable_sum
  intro s _
  have w := source_label_measurable (n:=n) (M:=M) s
  have d : Measurable (fun z : ℝ × FrameSpace => (z.1,frameLabel n M z.2 s)) :=
    measurable_fst.prodMk (w.comp measurable_snd)
  exact c.measurable.comp d

theorem opposite44_measurable (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)
    (K : Root) (u : Fin (n+1) → ℂ) :
    Measurable (fun z : ℝ × FrameSpace => frameOverlap44 L R F K u z.1 z.2) :=
  opposite44_sample (n:=n) (M:=M) (opposite44_continuous L R F K u)

end
end SlabHeat3D.EulerSum
