import SlabHeat3D.End152Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

/-- The integrand defining Q before multiplication by the time phase. -/
def kernel152 (A : Mat) (v w y z : Fin 4) (b e : J) (t : ℝ) :=
  ∑ i,coeff152 U K Δ ε A v w t i*(native44 U A t y i b*native44 U A t z i e)

theorem kernel152_cont (A : Mat) (v w y z : Fin 4) (b e : J) :
    Continuous (kernel152 p a s A v w y z b e) :=
  continuous_finset_sum _ fun i _ => (coeff152_cont p a s A v w i).mul
    ((native44_cont U A y i b).mul (native44_cont U A z i e))

theorem kernel152_mix {v w y z : Fin 4} (h : once152 v w y z)
    (b e : J) (t : ℝ) (c d : ℂ) (A D : Mat) :
    kernel152 p a s (c • A+d • D) v w y z b e t=
      c*kernel152 p a s A v w y z b e t+d*kernel152 p a s D v w y z b e t := by
  simp only [kernel152,coeff152,primitive150,cPair,Finset.sum_mul,Finset.mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
  exact product152_mix h (joined152_reads p a s t v i l) (joined152_reads p a s t w i r)
    (native152_reads p a s t y i b) (native152_reads p a s t z i e) _ c d A D

def flat152 (x : J × J → ℂ) : Mat := Matrix.of fun i j => x (i,j)

def kernelMap152 {v w y z : Fin 4} (h : once152 v w y z) (b e : J) (t : ℝ) :
    (J × J → ℂ) →ₗ[ℂ] ℂ where
  toFun x := kernel152 p a s (flat152 x) v w y z b e t
  map_add' x u := by
    simpa only [one_smul,one_mul] using kernel152_mix p a s h b e t 1 1 (flat152 x) (flat152 u)
  map_smul' c x := by
    simpa only [zero_smul,add_zero,zero_mul,RingHom.id_apply,smul_eq_mul] using
      kernel152_mix p a s h b e t c 0 (flat152 x) (flat152 x)

theorem kernel152_coordinates {v w y z : Fin 4} (h : once152 v w y z)
    (b e : J) (t : ℝ) (A : Mat) :
    kernel152 p a s A v w y z b e t=
      ∑ j : J × J,kernel152 p a s (flat152 (Pi.single j 1)) v w y z b e t*A j.1 j.2 :=
  linear_coordinates (kernelMap152 p a s h b e t) (fun j => A j.1 j.2)

end
end SlabHeat3D.EulerSum
