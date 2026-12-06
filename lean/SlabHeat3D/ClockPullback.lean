import SlabHeat3D.OrderedPair
import SlabHeat3D.ClockDomain
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "VType" => Matrix I I ℝ

def orderDensity (V : VType) (T : ℝ) :=
  (orderDomain T).indicator (fun p => ((1-p.1/T:ℝ):ℂ)*orderedSum V p)

def lagBox (L : ℝ) : Set FiveTimes :=
  {p | p.1 ∈ Ioo (-L) L ∧ p.2.1 ∈ Ioo p.1 L ∧ p.2.2.1 ∈ Ioo p.1 p.2.1 ∧
    p.2.2.2 ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)}

def lagDensity (V : VType) (T L : ℝ) :=
  (lagBox L).indicator (fun p => windowDensity V signedPorts T p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem window_pullback (V : VType) (T x y d e h : ℝ) :
    windowDensity V signedPorts T x y d (e,h)=
      (recordTent T (e+spanTime x y d+h):ℂ)*orderedSum V (fromLag (x,y,d,e,h)) := by
  let c := spanTime x y d
  let r := max d 0
  let s := max (-d) 0
  have m : r-s=d := by
    unfold r s
    rcases le_total 0 d with a|a
    · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a)]; ring
    · rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a)]; ring
  have q := pair_at_times V (e+c+h) (e+r) (e+r+(y-d)) (e+s) (e+s+(d-x)) e h r s
    (c-r-(y-d)) (c-s-(d-x)) rfl rfl (by ring) (by ring)
  rw [show e+r+(y-d)-(e+r)=y-d by ring,show e+s+(d-x)-(e+s)=d-x by ring,
    show e+r-(e+s+(d-x))=x by linarith,show e+r+(y-d)-(e+s)=y by linarith] at q
  exact congrArg ((recordTent T (e+c+h):ℂ)*·) q.symm

theorem clock_pullback (V : VType) {T L : ℝ} (ht : 0<T) (hl : T≤L) :
    orderDensity V T ∘ fromLag = lagDensity V T L := by
  classical
  funext ⟨x,y,d,e,h⟩
  simp only [Function.comp_apply,orderDensity,lagDensity,Set.indicator,clock_domain,
    window_pullback]
  by_cases k : lagInterior x y d e h ∧ e+spanTime x y d+h<T
  · obtain ⟨a,b,c⟩ := clock_inside hl k.1 k.2
    have m : (x,y,d,e,h) ∈ lagBox L := ⟨a,b,c,k.1.2.2.1,k.1.2.2.2⟩
    rw [if_pos k,if_pos m,clock_tent ht k.1,if_pos k.2]
    rfl
  rw [if_neg k]
  split
  · rename_i m
    have i : lagInterior x y d e h := ⟨m.2.2.1.1,m.2.2.1.2,m.2.2.2.1,m.2.2.2.2⟩
    rw [clock_tent ht i,if_neg (fun t => k ⟨i,t⟩),Complex.ofReal_zero,zero_mul]
  · rfl


end
end SlabHeat3D
