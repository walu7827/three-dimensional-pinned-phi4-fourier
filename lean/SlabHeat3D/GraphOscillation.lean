import SlabHeat3D.OscillationScale
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def graphOrder (j : Bool) : ℕ := if j then 3 else 4
def graphMass (j : Bool) (s : ℝ) := if j then 16*s else 512*s

theorem graph_mass_pos {s : ℝ} (hs : 0<s) (j : Bool) : 0<graphMass j s := by
  cases j <;> simp only [graphMass,Bool.false_eq_true,↓reduceIte] <;> positivity

theorem graph_lower {s : ℝ} (hs : 0<s) {j : Bool} {φ : ℝ → ℝ} {x : ℝ}
    (h : orderAt j s φ x) : 1≤graphMass j s*|lineD (graphOrder j) φ x| := by
  cases j <;> simp only [orderAt,graphOrder,graphMass,Bool.false_eq_true,↓reduceIte,
    lineD,abs_mul,abs_of_pos hs] at h ⊢ <;> linarith only [h]

/-- A graph on an open domain containing the integration segment. The
normal level L may vary between graphs. -/
structure LevelSegment (F : Direction → ℝ) (V : Set Direction) (o e n : Direction)
    (g : ℝ → ℝ) (L a b : ℝ) : Prop where
  domain : ∃ I : Set ℝ, IsOpen I ∧ Icc a b ⊆ I ∧
    (∀ x ∈ I, ContDiffAt ℝ ⊤ g x) ∧
    (∀ x ∈ I, levelPath o e n g x ∈ V) ∧
    ∀ x ∈ I, dir F n (levelPath o e n g x)=L

def graphPhase (F : Direction → ℝ) (o e n : Direction) (g : ℝ → ℝ) (L x : ℝ) :=
  F (levelPath o e n g x)-L*g x

variable {F : Direction → ℝ} {V : Set Direction} {s t a b L : ℝ} {o e n : Direction}
  {g : ℝ → ℝ} {j : Bool}

theorem graph_primitive (hs : 0<s) (ht : 0<t) (h : PatchType F s V e n j)
    (sm : ∀ z ∈ V, ContDiffAt ℝ ⊤ F z) (seg : LevelSegment F V o e n g L a b) :
    PrimitiveBound a b t (oscRate (graphOrder j) (graphMass j s) t) (graphPhase F o e n g L) := by
  obtain ⟨I,op,sub,hg,inside,level⟩ := seg.domain
  apply scaled_primitive (by cases j <;> decide) (graph_mass_pos hs j) ht
  · intro x hx
    have p := hg x (sub hx)
    have k : ContDiffAt ℝ ⊤ (levelPath o e n g) x :=
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).add (p.smul contDiffAt_const)
    exact ((sm _ (inside x (sub hx))).comp x k).sub (contDiffAt_const.mul p)
  · exact fun x hx => graph_lower hs (h.along o I g L op hg inside level x (sub hx))

theorem graph_oscillation (hab : a≤b) (hs : 0<s) (ht : 0<t) (h : PatchType F s V e n j)
    (sm : ∀ z ∈ V, ContDiffAt ℝ ⊤ F z) (seg : LevelSegment F V o e n g L a b)
    {w : ℝ → ℂ} (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x) :
    ‖∫ x in a..b, osc t (graphPhase F o e n g L) x*w x‖≤
      oscRate (graphOrder j) (graphMass j s) t*lineBudget a b w := by
  have k := graph_primitive hs ht h sm seg
  exact weight_primitive hab k.1 hw k.2

end Dispersion

end
end SlabHeat3D
