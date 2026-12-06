import SlabHeat3D.Join199Layer
import SlabHeat3D.Join199Late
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

variable (B : ℝ)
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)

local notation "M₀" => shiftMap199 (star194 U ν ε) U

local notation "Y₀" => fun η => layerY U R₀ (w₀ η)
local notation "X₀" => fun η => nextLayerX U R₀ (w₀ η)

local notation "Late" => LatePhaseZero (fun _ => 1) n (B*n)
variable (x : ℝ → ComplexSlots (SlabCoord (Site n M)) 2)
    (hx : ∀ v,LatePhaseZero (fun _ => 1) n (B*n) (fun η => x η v))

include hx in
theorem mean_late199 (j : ℕ) (v : Fin (layerPred j+3) → J) :
    Late (fun η => layerMean U (R₀ j) (η/n) (X₀ η (x η) j) v) := by
  have h := late_raise U⁻¹ (late_iterates U R₀ (memLp_const (1:ℂ)) hx j)
  have t := late_layer U h (R:=R₀ j) (memLp_const (1:ℂ)) v
  simp only [one_mul] at t
  exact t.scale _

include hx in
theorem piece_integrable199 (hn : 0<n) (hb : 0≤B) (i : ℕ) :
    Integrable (fun η => piece199 p a s B η (x η) i) := by
  let j := i+1
  let y : ℝ → ComplexSlots J (layerPred j+3) := fun η => Y₀ η (x η) (j+1)
  let avg := fun η => layerMean U (R₀ j) (η/n) (X₀ η (x η) j)
  have ht : 0≤B*(n:ℝ) := by positivity
  have h := late_iterates U R₀ (memLp_const (1:ℂ)) hx (j+1)
  have u (v) : Late (fun η => M₀ (y η) v) :=
    late_linear h ((LinearMap.proj v).comp M₀)
  have q (v) : Late (fun η => (avg η+(ε:ℂ)^2 • M₀ (y η)) v) :=
    late148_add (mean_late199 p a s B x hx j v) ((u v).scale _)
  have b := (late_physical_read p zero_le_one a hn s ht
    (x:=fun η => avg η+(ε:ℂ)^2 • M₀ (y η)) q).integrable
  have t := (late_physical_read p zero_le_one a hn s ht
    (x:=fun η => back199 p a s B η (x η) j) (back_late199 p a s B x hx hn j (by omega))).integrable
  simp only [one_mul] at b t
  exact (b.sub (t.const_mul (6*(ε:ℂ)))).const_mul ((ε:ℂ)^i)

include hx in
theorem paper_integrable199 (hn : 0<n) (hb : 0≤B) (L : ℕ) :
    Integrable (fun η => paper199 p a s B L η (x η)) := by
  have ht : 0≤B*(n:ℝ) := by positivity
  have y := late_iterates U R₀ (memLp_const (1:ℂ)) hx 1
  have q := (late_physical_read p zero_le_one a hn s ht
    (x:=fun η => action197 U 0 false (Y₀ η (x η) 1))
    (fun v => late_linear y ((LinearMap.proj v).comp (action197 U 0 false)))).integrable
  simp only [one_mul] at q
  exact (q.const_mul (6*(ε:ℂ))).add
    (integrable_finset_sum _ fun i _ => piece_integrable199 p a s B x hx hn hb i)

end
end SlabHeat3D.EulerSum
