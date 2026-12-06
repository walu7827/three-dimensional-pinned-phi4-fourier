import SlabHeat3D.BareFrozenCommutator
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

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

theorem polar_distance_add (A B C D : Mat) :
    hsDistance (A+B) (C+D)≤hsDistance A C+hsDistance B D := by
  simp only [hs_distance_formula]
  exact row_gap_add («V»:=V) (A:=A) (B:=C) (C:=B) (D:=D) le_rfl le_rfl

theorem polar_distance_project (A B : Mat) :
    hsDistance (packetOdd A) (packetOdd B)≤hsDistance A B := by
  have e : (fun i j => packetOdd A i j-packetOdd B i j)=packetOdd (A-B) := by
    funext i j
    simp only [packetOdd,packetSym,sub_apply]
    ring
  unfold hsDistance normalizedHSSq
  rw [e]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (packet_odd_hs _) slab_volume_pos.le)

omit [NeZero M] in
theorem polar_project_same (A B : Mat) :
    packetOdd (of (fun i j => (A i j+ -A (packetMirror i) (packetMirror j))/2)-B)=
      packetOdd (A-B) := by
  funext i j
  simp only [packetOdd,packetSym,sub_apply,of_apply,packet_mirror_twice]
  ring

theorem polar_near_sub {A B C D : BoardMatrices m} (a : HSNear A B) (b : HSNear C D) :
    HSNear (fun n i j => A n i j-C n i j) (fun n i j => B n i j-D n i j) := by
  have t := a.add (C:=D) (D:=C) (by
    unfold HSNear at *
    apply b.congr
    intro n
    unfold normalizedHSSq cMass
    simp_rw [norm_sub_rev (D n _ _) (C n _ _)])
  unfold HSNear at *
  apply t.congr
  intro n
  congr 1
  funext i j
  ring

theorem polar_near_distance {A B : BoardMatrices m} (a : HSNear A B) :
    Tendsto (fun n => hsDistance (A n) (B n)) atTop (𝓝 0) := by
  unfold HSNear at a
  simpa only [hsDistance,Real.sqrt_zero] using a.sqrt

end
end SlabHeat3D
