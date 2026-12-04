import SlabHeat3D.OrderedClock
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

abbrev FourTimes := ℝ × ℝ × ℝ × ℝ

def trackDomain (u : ℝ) : Set FourTimes :=
  {p | 0<p.1 ∧ p.1<p.2.1 ∧ p.2.1<u ∧ 0<p.2.2.1 ∧ p.2.2.1<p.2.2.2 ∧ p.2.2.2<u}

def orderDomain (T : ℝ) : Set FiveTimes :=
  {p | p.1 ∈ Ioo 0 T ∧ p.2 ∈ trackDomain p.1}

def lagInterior (x y d e h : ℝ) : Prop := x<d ∧ d<y ∧ 0<e ∧ 0<h

theorem clock_domain (T x y d e h : ℝ) :
    fromLag (x,y,d,e,h) ∈ orderDomain T ↔
      lagInterior x y d e h ∧ e+spanTime x y d+h<T := by
  simp only [fromLag,orderDomain,trackDomain,mem_setOf_eq,Set.mem_Ioo,lagInterior]
  have a : max d 0+(y-d)≤spanTime x y d := le_max_left _ _
  have b : max (-d) 0+(d-x)≤spanTime x y d := le_max_right _ _
  have i := le_max_right d (0:ℝ)
  have j := le_max_right (-d) (0:ℝ)
  constructor
  · rintro ⟨⟨_,t⟩,p,q,r,s,v,w⟩
    refine ⟨⟨by linarith,by linarith,?_,?_⟩,t⟩
    · rcases le_total d 0 with k|k
      · rw [max_eq_right k] at p; linarith
      · rw [max_eq_right (neg_nonpos.mpr k)] at s; linarith
    · unfold spanTime at r w
      rcases le_total (max d 0+(y-d)) (max (-d) 0+(d-x)) with k|k
      · rw [max_eq_right k] at w; linarith
      · rw [max_eq_left k] at r; linarith
  · rintro ⟨⟨p,q,r,s⟩,t⟩
    exact ⟨⟨by linarith,t⟩,by linarith,by linarith,by linarith,
      by linarith,by linarith,by linarith⟩

theorem clock_inside {T L x y d e h : ℝ} (hl : T≤L) (i : lagInterior x y d e h)
    (t : e+spanTime x y d+h<T) :
    x ∈ Ioo (-L) L ∧ y ∈ Ioo x L ∧ d ∈ Ioo x y := by
  obtain ⟨a,b,p,q⟩ := i
  have k := span_covers a.le b.le
  have v := abs_le.mp ((le_max_left _ _).trans k)
  have w := abs_le.mp ((le_max_right _ _).trans k)
  exact ⟨⟨by linarith,by linarith⟩,⟨a.trans b,by linarith⟩,a,b⟩

theorem clock_tent {T x y d e h : ℝ} (ht : 0<T) (i : lagInterior x y d e h) :
    recordTent T (e+spanTime x y d+h)=
      if e+spanTime x y d+h<T then 1-(e+spanTime x y d+h)/T else 0 := by
  obtain ⟨a,b,p,q⟩ := i
  have k := (abs_nonneg x).trans ((le_max_left _ _).trans (span_covers a.le b.le))
  rw [recordTent,abs_of_nonneg (by linarith)]
  split
  · exact max_eq_right (sub_nonneg.mpr ((div_le_one ht).mpr (by linarith)))
  · exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ ht).mpr (by linarith)))


end
end SlabHeat3D
