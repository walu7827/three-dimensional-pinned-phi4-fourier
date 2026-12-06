import SlabHeat3D.PolarBoardDistance
import SlabHeat3D.PolarReadModes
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

variable {f h : Sym}

theorem polar_blocks_add {A B : ∀ n,Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ}
    (a : HasBlocks (m:=m) A f) (b : HasBlocks (m:=m) B h) :
    HasBlocks (m:=m) (fun n => A n+B n) (fun x => f x+h x) :=
  fun i j => shift_rows_add (m:=m) (a i j) (b i j)

theorem polar_blocks_scale {A : ∀ n,Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ}
    (a : HasBlocks (m:=m) A f) (z : ℂ) :
    HasBlocks (m:=m) (fun n => z • A n) (fun x => z • f x) :=
  fun i j => shift_rows_scale (m:=m) (a i j) z

theorem polar_blocks_sub {A B : ∀ n,Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ}
    (a : HasBlocks (m:=m) A f) (b : HasBlocks (m:=m) B h) :
    HasBlocks (m:=m) (fun n => A n-B n) (fun x => f x-h x) := by
  simpa only [neg_smul,one_smul,sub_eq_add_neg] using
    polar_blocks_add a (polar_blocks_scale b (-1))

/-- The phase changes in a product of fixed shifts vanish before
the accuracy of the polynomial changes. -/
theorem polar_blocks_distance {A B : ∀ n,Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ}
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (a : HasBlocks (m:=m) A f) (b : HasBlocks (m:=m) B h)
    {r : ℝ} (p : Real.sqrt (matrixSymbolEnergy (fun x i j => f x i j-h x i j))<r) :
    ∀ᶠ n in atTop,hsDistance (A n) (B n)<r := by
  obtain ⟨κ,fi,Q,e,_,t⟩ := shift_freeze_blocks (m:=m) (polar_blocks_sub (m:=m) a b)
  letI := fi
  have eq : slabSymbol Q=(fun x i j => f x i j-h x i j) := by
    funext x i j
    exact e x i j
  have v := (polynomial_hs_limit g hg hm Q).2.sqrt
  rw [eq] at v
  have u := t.add v
  rw [zero_add] at u
  filter_upwards [u.eventually (gt_mem_nhds p)] with n hn
  have d := hs_distance_triangle (A n-B n) (slabQuantize Q) 0
  have z (C : Sq n) : hsDistance C 0=Real.sqrt (normalizedHSSq C) := by
    simp [hsDistance]
  rw [z,z] at d
  exact d.trans_lt hn

end
end SlabHeat3D
