import SlabHeat3D.Tower214Shift
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "E" => SlotLevel n M l
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ

private theorem poly_comm214 (P : RealPoly211) : Commute C (P.board C) := by
  unfold RealPoly211.board
  induction P with
  | const c => exact (Commute.one_right _).smul_right c
  | energy => exact ((Commute.refl _).mul_right (Commute.refl _)).neg_right
  | first => exact shift_comm214 p a s false
  | second => exact shift_comm214 p a s true
  | add _ _ ih jh => exact ih.add_right jh
  | mul _ _ ih jh => exact ih.mul_right jh

theorem board_comm214 (P Q : RealPoly211) : Commute C (board211 P Q C) :=
  (poly_comm214 p a s P).add_right ((poly_comm214 p a s Q).mul_right (Commute.refl _))

open scoped Matrix.Norms.Operator in
private theorem product_exp214 (X Y : G) (h : Commute X Y) :
    NormedSpace.exp (X+Y)=NormedSpace.exp X * NormedSpace.exp Y :=
  NormedSpace.exp_add_of_commute h

/-- R24 §3 on the open slab, with both faces retained. -/
theorem split214 (P Q : RealPoly211) (t : ℝ) :
    NormedSpace.exp (t • drift214 W ε P Q)=
      propMatrix192 W t * NormedSpace.exp ((ε^2*t) • board211 P Q C) := by
  rw [drift214,smul_add,product_exp214 _ _
    ((((board_comm214 (n:=n) (M:=M) p a s P Q).smul_right (ε^2)).smul_left t).smul_right t),
    propMatrix192,coefficient_exp192,smul_smul,mul_comm t]

/-- The independent choice in R24 §3 has a common bare periodic error.
The open norm bound may depend on that choice. -/
theorem choose214 {ν : ℝ} (hν : 0<ν) {δ : ℝ} (hd : 0<δ) :
    ∃ P Q : RealPoly211,
      (∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
        ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ) ∧
      ∀ (m : ℕ → ℕ) [∀ n,NeZero (m n)] (e : ℕ → ℝ) (b : ∀ n,0≤e n) (ℓ : ℝ),
        Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
        ∃ L : ℝ,0≤L ∧ ∀ᶠ n in atTop,∀ u : 3*e n<ν^4,
          ‖board211 P Q (energyDriftMatrix (hartreeEnergyRoot n (m n) hν zero_le_one (b n) u))ᵀ‖≤L := by
  obtain ⟨P,Q,h⟩ := periodic_approx211 hν hd
  exact ⟨P,Q,h,fun _ _ _ b _ scale => fixed_bound211 hν b scale P Q⟩

/-- Equation (216) with the two factors in their original order. -/
theorem physical_micro214 (hn : 0<n) (P Q : RealPoly211) (K : ℕ)
    (H : E 0) (g : ℝ → ℂ) (i : ℕ) (r : ℝ) :
    state214 W ε P Q K H g (i+1) r=ε • ∫ t in (0:ℝ)..(n:ℝ)*r,
      Real.exp (-damping214 l K (i+1)*t/n) •
        tensor214 (propMatrix192 W t * NormedSpace.exp ((ε^2*t) • board211 P Q C))
          (complexRaise W⁻¹ (state214 W ε P Q K H g i (r-t/n))) := by
  rw [micro_rise214 _ _ _ _ _ _ _ hn]
  simp_rw [split214 p a s]

end
end SlabHeat3D.EulerSum
