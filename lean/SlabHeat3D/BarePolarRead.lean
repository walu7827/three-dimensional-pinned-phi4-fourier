import SlabHeat3D.FrozenShortReturn
import SlabHeat3D.WaveFrameLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- Positive branch is true in branchAmplitude. Conjugation occurs
inside the projector only. The pairing of the two Hessians is bilinear. -/
def barePolarRead (A : Sym) (s : Bool) (x : PacketPoint) :=
  ∑ i,∑ j,conj (energyPolar s i)*A x i j*energyPolar s j

def bareTrace (h : PacketPoint → ℂ) (A : Sym) (x : PacketPoint) :=
  ∑ i,∑ j,branchMatrix h x i j*A x j i

theorem bare_polar_cont {A : Sym} (c : ∀ i j,Continuous (fun x => A x i j)) (s : Bool) :
    Continuous (barePolarRead A s) := by
  unfold barePolarRead
  fun_prop

theorem bare_polar_reverse {A : Sym} (e : ∀ x i j,A (reverseWave x) j i=A x i j)
    (x : PacketPoint) :
    barePolarRead A false x=barePolarRead A true (reverseWave x) := by
  have h (i : Bool) : energyPolar true i=conj (energyPolar false i) := by
    cases i <;> simp [energyPolar]
  unfold barePolarRead
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [e,h,h,starRingEnd_self_apply]
  ring

theorem bare_trace_split (h : PacketPoint → ℂ) (A : Sym) (x : PacketPoint) :
    bareTrace h A x=h x*barePolarRead A true x+
      h (reverseWave x)*barePolarRead A false x := by
  unfold bareTrace
  rw [sum_comm]
  simp only [branchMatrix,polarSymbol,Fintype.sum_bool,branchAmplitude,
    Bool.false_eq_true,if_true,if_false,barePolarRead,reverseWave]
  ring

/-- R9 (77). The negative branch gives the same integral after reversing
all three wave coordinates. This cancels the half from the quadratic trace. -/
theorem bare_trace_read {A : Sym} (e : ∀ x i j,A (reverseWave x) j i=A x i j)
    (h : PacketPoint → ℂ) (X : ℝ)
    (i : Integrable (fun k => h (X,k)*barePolarRead A true (X,k)) waveLaw) :
    (1/2:ℂ)*(∫ k,bareTrace h A (X,k) ∂waveLaw)=
      ∫ k,h (X,k)*barePolarRead A true (X,k) ∂waveLaw := by
  let g := fun k : SlabWave => h (X,k)*barePolarRead A true (X,k)
  have q (k : SlabWave) : bareTrace h A (X,k)=g k+g (-k) := by
    rw [bare_trace_split,bare_polar_reverse e]
    rfl
  have j : Integrable (fun k => g (-k)) waveLaw := (reverse_wave_law.integrable_comp i.aestronglyMeasurable).mpr i
  simp_rw [q]
  rw [integral_add (show Integrable g waveLaw from i) j,
    reverse_wave_law.integral_comp (MeasurableEquiv.neg SlabWave).measurableEmbedding g]
  change (1/2:ℂ)*((∫ k,g k ∂waveLaw)+(∫ k,g k ∂waveLaw))=∫ k,g k ∂waveLaw
  ring

end
end SlabHeat3D
