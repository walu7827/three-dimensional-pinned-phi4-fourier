import SlabHeat3D.Haar205Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ
local notation "Mat" => Matrix Bool Bool ℂ

def proj206 (s : Bool) : Mat := Matrix.of fun i j => energyPolar s i*conj (energyPolar s j)

def spin206 (ν : ℝ) : Sym := fun k => Matrix.of fun i j =>
  if i=j then 0 else if i then (bareFrequency ν (0,k):ℂ) else -(bareFrequency ν (0,k):ℂ)

def rate206 (ν : ℝ) (k : SlabWave) (s : Bool) :=
  Complex.I*(waveSign s:ℂ)*(bareFrequency ν (0,k):ℂ)

def block206 (A : Mat) (s r : Bool) := proj206 s*A*proj206 r

def diag206 (A : Mat) (s : Bool) :=
  ∑ i,conj (energyPolar s i)*(∑ j,A i j*energyPolar s j)

theorem complete206 : proj206 true+proj206 false=1 := by
  ext i j
  simpa only [proj206,Matrix.add_apply,of_apply,Matrix.one_apply,Fintype.sum_bool] using polar_pair i j

theorem diagonal_block206 (A : Mat) (s : Bool) :
    block206 A s s=diag206 A s • proj206 s := by
  ext i j
  simp only [block206,proj206,Matrix.mul_apply,of_apply,diag206,Matrix.smul_apply,
    smul_eq_mul,Fintype.sum_bool]
  ring

theorem split_blocks206 (A : Mat) :
    A=(block206 A true true+block206 A false false)+
      (block206 A true false+block206 A false true) := by
  have e : (proj206 true+proj206 false)*A*(proj206 true+proj206 false)=A := by
    rw [complete206,one_mul,mul_one]
  refine e.symm.trans ?_
  unfold block206
  simp only [add_mul,mul_add]
  abel

theorem spin_left206 (k : SlabWave) (s : Bool) :
    spin206 ν k*proj206 s=rate206 ν k s • proj206 s := by
  ext i j
  simp only [proj206,Matrix.mul_apply,of_apply,Matrix.smul_apply,smul_eq_mul,
    ←mul_assoc,←sum_mul]
  congr 1
  cases i <;> cases s <;>
    simp [spin206,rate206,waveSign,energyPolar] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem spin_right206 (k : SlabWave) (s : Bool) :
    proj206 s*spin206 ν k=rate206 ν k s • proj206 s := by
  ext i j
  cases i <;> cases j <;> cases s <;>
    simp [proj206,Matrix.mul_apply,spin206,rate206,waveSign,energyPolar] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem spin_block206 (A : Mat) (k : SlabWave) (s r : Bool) :
    spin206 ν k*block206 A s r-block206 A s r*spin206 ν k=
      (rate206 ν k s-rate206 ν k r) • block206 A s r := by
  rw [block206,←Matrix.mul_assoc,←Matrix.mul_assoc,spin_left206,Matrix.mul_assoc
    (proj206 s*A) (proj206 r),spin_right206,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,sub_smul]

end
end SlabHeat3D.EulerSum
