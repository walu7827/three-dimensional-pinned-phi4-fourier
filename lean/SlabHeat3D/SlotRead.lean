import SlabHeat3D.ImpactReversal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix

def recordLine (ν u ℓ l q : ℝ) :=
  localBracket (lineSymbol ν u) (physicalRecordSymbol ν ℓ l q)

def displacementRead (w : ℝ) := (w:ℂ)⁻¹/(Real.sqrt 2:ℂ)

theorem physical_entry (ν ℓ l q : ℝ) (x : PacketPoint) (i j : Bool) :
    physicalRecordSymbol ν ℓ l q x i j =
      (if i then 1 else (bareFrequency ν x:ℂ))*faceMatrixEntry ν ℓ l q i j x*
      (if j then 1 else (bareFrequency ν x:ℂ)) := by
  cases i <;> cases j <;> simp [physicalRecordSymbol,Matrix.mul_apply,bareSymbol]

theorem left_read {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) (x : PacketPoint) (s b : Bool) :
    (∑ i,(if b then physicalRecordSymbol ν ℓ l q x else 1) b i*
      (inverseScale (bareFrequency ν x) i*energyPolar s i))=
    displacementRead (bareFrequency ν x)*
      (if b then lineRate (bareFrequency ν x) s*faceImpactSymbol ν ℓ l q x s else 1) := by
  cases b
  · simp [one_apply,inverseScale,energyPolar,displacementRead,div_eq_mul_inv]
  · have w : (bareFrequency ν x:ℂ)≠0 := by exact_mod_cast (bare_frequency_pos p x).ne'
    have a (i : Bool) :
        physicalRecordSymbol ν ℓ l q x true i*(inverseScale (bareFrequency ν x) i*energyPolar s i)=
        faceMatrixEntry ν ℓ l q true i x*energyPolar s i := by
      cases i <;> simp [physical_entry,inverseScale]
      field_simp
    simp only [if_true,a,faceMatrixEntry,polar_symbol_action]
    cases s <;> simp [displacementRead,lineRate,waveSign,energyPolar] <;> field_simp

theorem right_read {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) (x : PacketPoint) (s b : Bool) :
    (∑ i,(if b then turnSymbol (physicalRecordSymbol ν ℓ l q (reverseWave x)) else 1) b i*
      (inverseScale (bareFrequency ν x) i*conj (energyPolar s i)))=
    displacementRead (bareFrequency ν x)*
      (if b then lineRate (bareFrequency ν x) s*faceImpactSymbol ν ℓ l q x (!s) else 1) := by
  have h := left_read p ℓ l q (reverseWave x) s b
  rw [reverse_frequency,reverse_impact] at h
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  cases b <;> cases i <;> cases s <;> simp [turnSymbol,energyPolar,neg_div]

end
end SlabHeat3D
