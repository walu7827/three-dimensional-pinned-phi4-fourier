import SlabHeat3D.Cross198Dom
import SlabHeat3D.Near196Integral
import SlabHeat3D.Tail200Limit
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
local notation "O" => physicalGrade p zero_le_one a U
local notation "S₀" => fun η => sourceRead (M:=M) ν 1 ε (B*n) (η/n)

/-- The Q₄ term of (199) uses the position return at time zero. -/
def first199 (η : ℝ) (x : ComplexSlots J 2) :=
  (6*(ε:ℂ))*S₀ η (O (action197 U 0 false (layerY U R₀ (w₀ η) x 1)))

def initialGap199 (η : ℝ) (x : ComplexSlots J 2) :=
  appellStart p zero_le_one a (η/n) s R₀ (fun _ => 1) x (B*n)-
    incomingRead p zero_le_one a (η/n) s R₀ (fun _ => 1) x (B*n) 1-
    first199 p a s B η x

theorem initial_bound199 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) :
    let K := nextLayerX U R₀ (w₀ η) x 1
    let Y := layerY U R₀ (w₀ η) x 1
    ‖initialGap199 p a s B η x‖≤Real.sqrt B*Real.sqrt (testPower ν 1 ε
      (energyAppellTensor U (gibbs n M ν 1 ε) K-O K-
        (6*(ε:ℂ)) • O (action197 U 0 false Y))) := by
  intro K Y
  have ht : 0≤B*(n:ℝ) := by positivity
  have i := temperate_complex_mem p zero_le_one a
    (energy_tensor_growth U (gibbs n M ν 1 ε) K)
  have g := temperate_complex_mem p zero_le_one a
    (grade_growth (physical_grade_spec p zero_le_one a U K))
  have h := (temperate_complex_mem p zero_le_one a
    (grade_growth (physical_grade_spec p zero_le_one a U (action197 U 0 false Y)))).const_smul
      (6*(ε:ℂ))
  have t := source_read_bound p zero_le_one a hn (η/n) ht ((i.sub g).sub h)
  rw [source_read_sub p zero_le_one a hn _ ht (i.sub g) h,
    source_read_sub p zero_le_one a hn _ ht i g,source_read_smul] at t
  have b : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  exact t.trans (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _))

theorem initial_integrable199 (hn : 0<n) (hb : 0≤B) (x : ℝ → ComplexSlots J 2)
    (h : ∀ v,LatePhaseZero (fun _ => 1) n (B*n) (fun η => x η v)) :
    Integrable (fun η => initialGap199 p a s B η (x η)) := by
  have ht : 0≤B*(n:ℝ) := by positivity
  have i := appell_start_integrable p zero_le_one a hn s ht R₀ (memLp_const (1:ℂ)) h
  have g := incoming_read_integrable p zero_le_one a hn s ht R₀ (memLp_const (1:ℂ)) h 1
  have y := late_iterates U R₀ (memLp_const (1:ℂ)) h 1
  have q := (late_physical_read p zero_le_one a hn s ht
    (x:=fun η => action197 U 0 false (layerY U R₀ (w₀ η) (x η) 1))
    (fun v => late_linear y ((LinearMap.proj v).comp (action197 U 0 false)))).integrable
  simp only [one_mul] at i g q
  exact (i.sub g).sub (q.const_mul (6*(ε:ℂ)))

end
end SlabHeat3D.EulerSum
