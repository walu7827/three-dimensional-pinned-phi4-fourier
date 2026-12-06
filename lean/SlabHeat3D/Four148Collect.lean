import SlabHeat3D.Four148Offsets
import SlabHeat3D.Four148Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Ph" => Phase n M
local notation "Four" => Fin 4 → J
local notation "Rows" => Fin 4 → J → ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

local notation "Six" => Fin 6 → J
local notation "Board" => Bool → S
local notation "Edges" => Fin 6 → S → J → ℂ

def contracted148 (F : Edges) (f : Board) (b : Kept148) : Rows :=
  fun i => F (takeFour148 b i) (f (place148 (takeFour148 b i)))

def outside148 (F : Edges) (f : Board) (b : Kept148) (y : Fin 2 → J) :=
  ∏ i,F (retain148 b i) (f (place148 (retain148 b i))) (y i)

theorem four148_free (V : Root) (μ : Measure Ph) [IsProbabilityMeasure μ]
    (P : S → S → ℂ) (F : Edges) (f : Board) (b : Kept148) (y : Fin 2 → J) :
    (∑ u : Six,if u ∘ retain148 b=y then
      (jointCumulant μ (fun i x => energyChart V x (u i)) (rest148 b):ℂ)*free148 P F f u
      else 0)=P (f false) (f true)*outside148 F f b y*
        readFour148 V μ (contracted148 F f b) := by
  let e := splitFour148 J b
  let g := fun w : (Fin 2 → J) × Four =>
    if w.1=y then P (f false) (f true)*outside148 F f b w.1*
      (cumulant148 V μ w.2*∏ i,contracted148 F f b i (w.2 i)) else 0
  refine Eq.trans (Fintype.sum_equiv e _ g ?_) ?_
  · intro u
    change _=if u ∘ retain148 b=y then P _ _*outside148 F f b (u ∘ retain148 b)*
      (cumulant148 V μ (u ∘ takeFour148 b)*∏ i,contracted148 F f b i (u (takeFour148 b i))) else 0
    split
    · rw [←taken148,joint_cumulant_map _ _ _ Finset.univ_nonempty,free148,splitFour148_prod b]
      unfold outside148 contracted148 cumulant148
      simp only [Function.comp_apply,Function.comp_def]
      ring
    · rfl
  · rw [Fintype.sum_prod_type,Fintype.sum_eq_single y]
    · simp only [g,if_true,readFour148,mul_sum]
    · intro j hj
      simp [g,hj]

def incidence148 (r : ℕ) := Finset.univ.filter (fun b : Kept148 => count148 (rest148 b)=r)

def offsetPoint148 (V : Root) (μ : Measure Ph) (A : Mat) (r : ℕ) (t : ℝ)
    (y : Fin 2 → J) :=
  ∑ b ∈ incidence148 r,∑ v,∑ f : Board,
    link148 V A t v (f false) (f true)*outside148 (legs148 V A t v) f b y*
      displacement148 μ (nativeFour148 V (contracted148 (legs148 V A t v) f b)) (f true)

/-- Exact coefficient of the connected fourth block of (148), before
time integration. The incidence filter counts labelled choices only. -/
theorem four148_point (A : Mat) (r : ℕ) (t : ℝ) (y : Fin 2 → J) :
    collect148 (labelledSixth U A t) (connected148 U G r) 2 y=
      offsetPoint148 U G A r t y := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  rw [offsetPoint148,incidence148,sum_filter,collect148,free148_labels]
  refine sum_congr rfl fun b _ => ?_
  unfold connected148
  by_cases h : count148 (rest148 b)=r
  · rw [if_pos h]
    change (∑ u : Six,if u ∘ retain148 b=y then
      ((if count148 (rest148 b)=r then jointCumulant G (fun i x => energyChart U x (u i)) (rest148 b)
        else 0:ℝ):ℂ)*_ else 0)=_
    have w (q : Prop) [Decidable q] {I : Type} [Fintype I] (g : I → ℂ) :
        (if q then ∑ j,g j else 0)=∑ j,if q then g j else 0 := by by_cases c : q <;> simp [c]
    simp only [if_pos h,Finset.sum_apply,mul_sum,w]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [four148_free,readFour148_offsets p a s _ (f true) (anchorRow148 U A t v b f)]
  · simp [rest148] at h
    simp [rest148,h]

end
end SlabHeat3D.EulerSum
