import SlabHeat3D.PairAverage
import SlabHeat3D.PolarLine
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

abbrev FourSigns := Fin 4 → Bool

def wavePhase (ν X : ℝ) (k : FreeWaves) (s : FourSigns) : ℝ :=
  ∑ t,waveSign (s t)*bareFrequency ν (X,closedWaves k t)

def waveDenominator (ν X : ℝ) (k : FreeWaves) : ℂ :=
  ∏ t,(bareFrequency ν (X,closedWaves k t):ℂ)^2

def slotSum (ν ℓ l q X : ℝ) (k : FreeWaves) (s : FourSigns) (right : Bool) :=
  ∑ t,signedLeg ν ℓ l q (X,closedWaves k t) (s t) right

def fourAmplitude (ν ℓ l q X : ℝ) (k : FreeWaves) (s : FourSigns) :=
  slotSum ν ℓ l q X k s false*slotSum ν ℓ l q X k s true/waveDenominator ν X k

def fourPhaseTerm (ν u ℓ l q X : ℝ) (s : FourSigns) (k : FreeWaves) :=
  Complex.exp (-Complex.I*u*wavePhase ν X k s)*fourAmplitude ν ℓ l q X k s

theorem line_weight_product (ν u X : ℝ) (k : FreeWaves) (s : FourSigns) :
    (∏ t,lineWeight ν u (X,closedWaves k t) (s t))=
    Complex.exp (-Complex.I*u*wavePhase ν X k s)/(16*waveDenominator ν X k) := by
  simp only [lineWeight,prod_div_distrib,prod_mul_distrib,←Complex.exp_sum,wavePhase,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,waveDenominator,prod_const,card_univ,Fintype.card_fin]
  have e (t) : lineRate (bareFrequency ν (X,closedWaves k t)) (s t)*u=
      -Complex.I*u*((waveSign (s t):ℂ)*bareFrequency ν (X,closedWaves k t)) := by
    unfold lineRate
    ring
  simp_rw [e]
  norm_num

theorem paired_polar {ν : ℝ} (p : 0<ν) (u ℓ l q X : ℝ) (i j : Fin 4) (k : FreeWaves) :
    pairedProduct (recordLine ν u ℓ l q) X i j k=
    ∑ s : FourSigns,(∏ t,lineWeight ν u (X,closedWaves k t) (s t))*
      (-Complex.I*signedLeg ν ℓ l q (X,closedWaves k i) (s i) false)*
      (-Complex.I*signedLeg ν ℓ l q (X,closedWaves k j) (s j) true) := by
  simp only [pairedProduct,chosenLine,record_line_polar p,decide_eq_true_eq]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  simp only [prod_mul_distrib,Fintype.prod_ite_eq']

end
end SlabHeat3D
