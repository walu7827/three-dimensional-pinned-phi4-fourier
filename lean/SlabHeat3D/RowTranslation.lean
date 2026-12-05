import SlabHeat3D.FiniteShiftReduction
import SlabHeat3D.ModeSymmetries
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

abbrev RelativeStep := ℤ × ℤ × ℤ
abbrev SlabWave := WaveCircle × WaveCircle × WaveCircle

def wrapStep (n M : ℕ) [NeZero M] (h : RelativeStep) : Site n M :=
  (h.1,h.2.1,h.2.2)

def stepWave (h : RelativeStep) (k : SlabWave) :=
  fourier h.1 k.1*(fourier h.2.1 k.2.1*fourier h.2.2 k.2.2)

/-- One finite translation in R6 (52). The size-dependent scalar
retains phases from reading a position character on a shifted row. -/
structure RowTerm where
  step : RelativeStep
  freq : ℤ
  weight : ℕ → ℂ
  limit : ℂ
  tends : Tendsto weight atTop (𝓝 limit)

def rowEntry (t : RowTerm) (a b : I) : ℂ :=
  if b=a+wrapStep n M t.step then
    t.weight n*fourier t.freq (unitAngle (rowPosition a.1)) else 0

def rowValue (t : RowTerm) (X : ℝ) := t.limit*fourier t.freq (unitAngle X)

def rowSymbol (t : RowTerm) (x : PacketPoint) := rowValue t x.1*stepWave t.step x.2

def composeRow (s t : RowTerm) : RowTerm where
  step := s.step+t.step
  freq := s.freq+t.freq
  weight := fun n => s.weight n*t.weight n*rowPhase t.freq s.step.1 n
  limit := s.limit*t.limit
  tends := by simpa only [mul_one] using (s.tends.mul t.tends).mul (row_phase_limit t.freq s.step.1)

def transposeRow (t : RowTerm) : RowTerm where
  step := -t.step
  freq := t.freq
  weight := fun n => t.weight n*rowPhase t.freq (-t.step.1) n
  limit := t.limit
  tends := by simpa only [mul_one] using t.tends.mul (row_phase_limit t.freq (-t.step.1))

theorem compose_row_entry (s t : RowTerm) (a b : I) :
    rowEntry (composeRow s t) a b=∑ z,rowEntry s a z*rowEntry t z b := by
  have e : wrapStep n M (s.step+t.step)=wrapStep n M s.step+wrapStep n M t.step := by
    simp [wrapStep]
  simp only [rowEntry,composeRow,ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true,e,add_assoc,
    Prod.fst_add,fourier_add]
  split
  · rw [show (wrapStep n M s.step).1=(s.step.1:N) from rfl,row_character_shift]
    ring
  · rw [mul_zero]

theorem transpose_row_entry (t : RowTerm) (a b : I) :
    rowEntry (transposeRow t) a b=rowEntry t b a := by
  have e : wrapStep n M (-t.step)= -wrapStep n M t.step := by simp [wrapStep]
  have k : b=a+ -wrapStep n M t.step ↔ a=b+wrapStep n M t.step := by
    rw [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]
  simp only [rowEntry,transposeRow,e,←k]
  split
  next h =>
    subst b
    rw [Prod.fst_add,Prod.fst_neg,show (wrapStep n M t.step).1=(t.step.1:N) from rfl,←Int.cast_neg]
    change _=t.weight n*fourier t.freq (unitAngle
      (rowPosition (a.1+(((-t.step.1):ℤ):N))))
    rw [row_character_shift,mul_assoc]
  next => rfl

theorem compose_row_symbol (s t : RowTerm) (x : PacketPoint) :
    rowSymbol (composeRow s t) x=rowSymbol s x*rowSymbol t x := by
  simp only [rowSymbol,rowValue,stepWave,composeRow,Prod.fst_add,Prod.snd_add,fourier_add]
  ring

theorem transpose_row_symbol (t : RowTerm) (x : PacketPoint) :
    rowSymbol (transposeRow t) x=rowSymbol t (reverseWave x) := by
  simp [rowSymbol,rowValue,stepWave,transposeRow,reverseWave]

end
end SlabHeat3D
