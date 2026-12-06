import SlabHeat3D.Top210Terms
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (B : ℝ)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)
local notation "Y" => fun η => layerY U R₀ (w₀ η)
local notation "X" => fun η => nextLayerX U R₀ (w₀ η)
local notation "O" => physicalGrade p zero_le_one a U
local notation "S₀" => fun η => sourceRead (M:=M) ν 1 ε (B*n) (η/n)

def omitted210 (η : ℝ) (x : ComplexSlots J 2) (i : ℕ) :=
  mean210 p a s B η x i+static210 p a s B η x (i+1)

/-- At L=i+1, use L₀=L+1 in (200). The last descent stays in the sum. -/
theorem telescope210 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (i : ℕ) :
    paper199 p a s B (i+2) η x-paper210 p a s B (i+1) η x=
      (∑ j ∈ range (i+1),retained207 p a s B η x j)+omitted210 p a s B η x i := by
  have init : first199 p a s B η x=static210 p a s B η x 0 := by
    let t := S₀ η (O (action197 U 0 false (Y η x 1)))
    change 6*(ε:ℂ)*t=(ε:ℂ)^1*(if (0:ℕ)=0 then 6*t else _)
    rw [if_pos rfl,pow_one]
    ring
  have h (L : ℕ) : first199 p a s B η x+(∑ j ∈ range L,piece199 p a s B η x j)=
      (∑ j ∈ range L,mean210 p a s B η x j)+(∑ j ∈ range L,diagonal210 p a s B η x j)+
      (∑ j ∈ range L,retained207 p a s B η x j)+static210 p a s B η x L := by
    induction L with
    | zero => simp [init]
    | succ L ih =>
      simp only [sum_range_succ]
      rw [←add_assoc,ih,add_assoc _ (static210 _ _ _ _ _ _ _),piece_eq210 p a s B hn hb]
      abel
  simp only [paper199,paper210,omitted210,show i+2-1=i+1 by omega,Nat.add_sub_cancel,h]
  rw [sum_range_succ (f:=mean210 p a s B η x)]
  abel

theorem omitted_integrable210 (hn : 0<n) (hb : 0≤B) (x : ℝ → ComplexSlots J 2)
    (hx : ∀ v,LatePhaseZero (fun _ => 1) n (B*n) (fun η => x η v)) (i : ℕ) :
    Integrable (fun η => omitted210 p a s B η (x η) i) := by
  let j := i+1
  let y : ℝ → ComplexSlots J (layerPred j+3) := fun η => Y η (x η) (j+1)
  let f := shiftMap199 (k:=layerPred j+2) (star194 U ν ε) U
  have ht : 0≤B*(n:ℝ) := by positivity
  have h := late_iterates U R₀ (memLp_const (1:ℂ)) hx (j+1)
  have q := (late_physical_read p zero_le_one a hn s ht
    (x:=fun η => f (y η)) (fun v => late_linear h ((LinearMap.proj v).comp f))).integrable
  have b := (late_physical_read p zero_le_one a hn s ht
    (x:=fun η => layerMean U (R₀ j) (η/n) (X η (x η) j))
    (mean_late199 p a s B x hx j)).integrable
  simp only [one_mul] at b q
  simp only [omitted210,static210,Nat.succ_ne_zero,↓reduceIte]
  exact (b.const_mul ((ε:ℂ)^i)).add (q.const_mul ((ε:ℂ)^(j+1)))

end
end SlabHeat3D.EulerSum
