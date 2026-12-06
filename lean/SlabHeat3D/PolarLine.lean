import SlabHeat3D.SlotRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix

private theorem separate_reads (a b d v : Bool → ℂ) :
    (∑ j,(∑ i,a i*(d i*polarSymbol v i j*d j))*b j)=
    ∑ s,v s*(∑ i,a i*(d i*energyPolar s i))*(∑ j,b j*(d j*conj (energyPolar s j))) := by
  simp only [polarSymbol,sum_mul,mul_sum]
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def signedLeg (ν ℓ l q : ℝ) (x : PacketPoint) (s right : Bool) :=
  (waveSign s:ℂ)*bareFrequency ν x*faceImpactSymbol ν ℓ l q x (if right then !s else s)

def lineWeight (ν u : ℝ) (x : PacketPoint) (s : Bool) :=
  Complex.exp (lineRate (bareFrequency ν x) s*u)/(2*(bareFrequency ν x:ℂ)^2)

/-- Each slot contributes -i times its signed leg. The right record
is evaluated on the opposite branch with the same complex clock. -/
theorem record_line_polar {ν : ℝ} (p : 0<ν) (u ℓ l q : ℝ) (x : PacketPoint) (a b : Bool) :
    recordLine ν u ℓ l q a b x=∑ s,lineWeight ν u x s*
      (if a then -Complex.I*signedLeg ν ℓ l q x s false else 1)*
      (if b then -Complex.I*signedLeg ν ℓ l q x s true else 1) := by
  let A := if a then physicalRecordSymbol ν ℓ l q x else 1
  let B := if b then turnSymbol (physicalRecordSymbol ν ℓ l q (reverseWave x)) else 1
  have e := separate_reads (A a) (B b) (inverseScale (bareFrequency ν x))
    (fun s => Complex.exp (lineRate (bareFrequency ν x) s*u))
  unfold A B at e
  simp_rw [left_read p,right_read p] at e
  simp only [recordLine,localBracket,mul_apply,transpose_apply,lineSymbol]
  rw [e]
  have d : displacementRead (bareFrequency ν x)^2=1/(2*(bareFrequency ν x:ℂ)^2) := by
    have h : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
    rw [displacementRead,div_pow,h,inv_pow]
    simp only [div_eq_mul_inv,mul_inv,one_mul,mul_comm]
  apply sum_congr rfl
  intro s _
  have v (f : ℂ) : lineRate (bareFrequency ν x) s*f=
      -Complex.I*((waveSign s:ℂ)*bareFrequency ν x*f) := by unfold lineRate; ring
  rw [lineWeight,div_eq_mul_one_div,←d]
  simp only [signedLeg,if_true,Bool.false_eq_true,if_false,v]
  ring

end
end SlabHeat3D
