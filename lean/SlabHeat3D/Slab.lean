import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The geometry and oriented inward heat in R1, before equation (1).
The parameter n counts normal bonds, M is the period in each transverse direction.
The two bath faces are distinct for n > 0. -/
namespace SlabHeat3D
open scoped BigOperators
noncomputable section

abbrev Face (M : ℕ) := ZMod M × ZMod M
abbrev Site (n M : ℕ) := Fin (n+1) × Face M
abbrev Field (n M : ℕ) := Site n M → ℝ
def area (M : ℕ) : ℝ := (M : ℝ)^2

theorem card_face (M : ℕ) [NeZero M] : Fintype.card (Face M) = M^2 := by
  simp [Face, ZMod.card, pow_two]

def left {n M : ℕ} (a : Face M) : Site n M := (0,a)
def right {n M : ℕ} (a : Face M) : Site n M := (Fin.last n,a)

theorem faces_disjoint {n M : ℕ} (hn : 0 < n) (a b : Face M) : left (n:=n) a ≠ right b := by
  intro h
  have h' := congrArg (fun s : Site n M => s.1.val) h
  change 0 = n at h'
  omega

def shiftY {M : ℕ} (a : Face M) : Face M := (a.1+1,a.2)
def shiftZ {M : ℕ} (a : Face M) : Face M := (a.1,a.2+1)

def potential {n M : ℕ} [NeZero M] (ν g ε : ℝ) (q : Field n M) : ℝ :=
  (∑ s : Site n M, (ν^2 * q s ^ 2 / 2 + ε * q s ^ 4 / 4)) +
  g/2 * ((∑ j : Fin n, ∑ a : Face M, (q (j.succ,a) - q (j.castSucc,a))^2) +
    ∑ s : Site n M, ((q (s.1,shiftY s.2) - q s)^2 + (q (s.1,shiftZ s.2) - q s)^2))

def hamiltonian {n M : ℕ} [NeZero M] (ν g ε : ℝ) (q p : Field n M) : ℝ :=
  (∑ s, p s ^ 2 / 2) + potential ν g ε q

def sectionCurrent {n M : ℕ} [NeZero M] (g : ℝ) (q p : Field n M) (j : Fin n) : ℝ :=
  ∑ a : Face M, -g / 2 * (p (j.castSucc,a) + p (j.succ,a)) * (q (j.succ,a) - q (j.castSucc,a))

def sigma {n M : ℕ} [NeZero M] (p : Field n M) : ℝ :=
  ((∑ a : Face M, (p (left a)^2 - 1)) - ∑ a : Face M, (p (right a)^2 - 1)) / 2

/-- Difference of the inward Itô heat drifts divided by two, at a fixed state. -/
def netDrift {n M : ℕ} [NeZero M] (d : ℝ) (p : Field n M) : ℝ :=
  ((∑ a : Face M, (1 + d/2 - p (left a)^2)) -
    ∑ a : Face M, (1 - d/2 - p (right a)^2)) / 2

theorem netDrift_eq {n M : ℕ} [NeZero M] (d : ℝ) (p : Field n M) :
    netDrift d p = area M * d / 2 - sigma p := by
  simp [netDrift, sigma, Finset.sum_sub_distrib, area]
  ring

theorem area_ne_zero (M : ℕ) [NeZero M] : area M ≠ 0 := by
  unfold area
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M))

theorem netDrift_per_area {n M : ℕ} [NeZero M] (d : ℝ) (p : Field n M) :
    netDrift d p / area M = d / 2 - sigma p / area M := by
  rw [netDrift_eq]
  field_simp [area_ne_zero M]

end
end SlabHeat3D
