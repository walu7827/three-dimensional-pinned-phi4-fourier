import SlabHeat3D.Local203Bound
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => Matrix J J ℝ
variable {B : ℝ}
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)
local notation "Y₀" => fun η => layerY U R₀ (w₀ η)

theorem paired_integrable203 (hn : 0<n) (hb : 0≤B) (x : ℝ → ComplexSlots J 2)
    (hx : ∀ v,LatePhaseZero (fun _ => 1) n (B*n) (fun η => x η v)) (j : ℕ) :
    Integrable (fun η => paired203 p a s B η (x η) j) := by
  have ht : 0≤B*(n:ℝ) := by positivity
  let y : ℝ → ComplexSlots J (layerPred j+3) := fun η => Y₀ η (x η) (j+1)
  have h := late_iterates U R₀ (memLp_const (1:ℂ)) hx (j+1)
  have v (D : G) (u) : LatePhaseZero (fun _ => 1) n (B*n)
      (fun η => slotsMap203 D (y η) u) :=
    late_linear h ((LinearMap.proj u).comp (slotsMap203 D))
  have r (u) : LatePhaseZero (fun _ => 1) n (B*n) (fun η => gap203 p a s B η (x η) j u) := by
    have b := back_late199 p a s B x hx hn (j+1) (by omega) u
    have d := late148_add (late148_add (v (old203 U ν ε j) u) (b.scale (-6)))
      ((v (localMatrix203 U B) u).scale (-1))
    simpa only [gap203,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_mul,one_mul,sub_eq_add_neg] using d
  have i := (late_physical_read p zero_le_one a hn s ht
    (x:=fun η => gap203 p a s B η (x η) j) r).integrable
  simp only [one_mul] at i
  exact i.const_mul _

end
end SlabHeat3D.EulerSum
