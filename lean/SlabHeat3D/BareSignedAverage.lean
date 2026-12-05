import SlabHeat3D.BareSlotLine
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open private pair_class from SlabHeat3D.PairAverage
open private collect_slots from SlabHeat3D.SignedFourAverage

def bareSlotSum (ν X : ℝ) (g : Fn) (k : FreeWaves) (s : FourSigns) :=
  ∑ i,bareSignedLeg ν g (X,closedWaves k i) (s i)

def bareAmplitude (ν X : ℝ) (h f : Fn) (s : FourSigns) (k : FreeWaves) :=
  bareSlotSum ν X h k s*bareSlotSum ν X f k s/waveDenominator ν X k

def barePhaseTerm (ν t X : ℝ) (h f : Fn) (s : FourSigns) (k : FreeWaves) :=
  Complex.exp (-Complex.I*t*wavePhase ν X k s)*bareAmplitude ν X h f s k

def bareCosTerm (ν t X : ℝ) (h f : Fn) (s : FourSigns) (k : FreeWaves) :=
  (Real.cos (t*wavePhase ν X k s):ℂ)*bareAmplitude ν X h f s k

theorem bare_work_average (ν t X : ℝ) (h f : Fn) :
    bareInfiniteWork ν h f X t=(24/4^2:ℂ)*∑ i,∑ j,pairedFour (bareWorkLine ν t h f) X i j := by
  have e (a b : Fn) : localFour a a b (shiftLink (bareInitialSide h) (barePositionSide ν t)) X=
      localFour a a (shiftLink (bareInitialSide h) (barePositionSide ν t)) b X :=
    tsum_congr fun _ => by ring
  simp_rw [pair_class]
  simp +decide only [Fin.sum_univ_four,bareInfiniteWork,bareInfinitePair,bareWorkLine,bareSlotRow,
    bareMovingRow,if_true,if_false,e]
  ring

/-- R9 after (79). The product of the two imaginary factors is positive
before the outer minus of (78). All four wave denominators are retained. -/
theorem bare_signed_average (p : 0<ν) (t X : ℝ) (h f : Fn) (k : FreeWaves) :
    (24/4^2:ℂ)*(∑ i,∑ j,pairedProduct (bareWorkLine ν t h f) X i j (-k))=
    (3/32:ℂ)*∑ s,barePhaseTerm ν t X h f s k := by
  let w := fun s : FourSigns => ∏ r,lineWeight ν t (X,closedWaves k r) (s r)
  let a := fun s : FourSigns => fun i => bareSignedLeg ν h (X,closedWaves k i) (s i)
  let b := fun s : FourSigns => fun i => bareSignedLeg ν f (X,closedWaves k i) (s i)
  have e : (∑ i,∑ j,∑ s,w s*(-Complex.I*a s i)*(Complex.I*b s j))=
      ∑ s,w s*(∑ i,a s i)*(∑ j,b s j) := by
    simpa only [neg_mul,mul_neg,neg_neg,Finset.sum_neg_distrib] using
      collect_slots w a (fun s j => -b s j)
  simp_rw [bare_paired_polar p]
  rw [e,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  dsimp only [w,a,b]
  rw [line_weight_product,barePhaseTerm,bareAmplitude,bareSlotSum,bareSlotSum]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end
end SlabHeat3D
