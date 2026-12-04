import SlabHeat3D.LayerBalance
import SlabHeat3D.LayerSum
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℂ 2 G
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "N" => (n:ℝ)
variable (hn : 0<n)
local notation "Λ" => slabRead (n:=n) (M:=M) ν g ε
variable {B : ℝ} {k : ℕ}
local notation "Wave" => GradeCurve (n:=n) (M:=M) hν hg he B
local notation "Lo" => layerDown hν hg he
local notation "Mid" => layerSame hν hg he
local notation "Hi" => layerUp hν hg he
local notation "Dt" => layerSlope hν hg he

/-- Physical form of (221). Here a includes the chosen same-level
evolution and damping. The equations are required only on the open interval. -/
theorem finite_layer_identity (hn : 0<n) (hb : 0≤B) (m : ℕ) (z : ∀ i, Wave (k+i))
    (f : ℝ → H) (a : ℕ → ℝ → H) (cf : ContinuousOn f (Icc 0 B))
    (ca : ∀ i≤m, ContinuousOn (a i) (Icc 0 B))
    (first : ∀ r ∈ Ioo 0 B, Dt (z 0) r=f r+a 0 r)
    (step : ∀ i<m, ∀ r ∈ Ioo 0 B, Dt (z (i+1)) r=N • Hi (z i) r+a (i+1) r) :
    0=Λ B f-N • Λ B (Lo (z 0))+
      (∑ i ∈ Finset.range m, Λ B (a i-N • Mid (z i)-N • Lo (z (i+1))))+
      Λ B (a m-N • Mid (z m))-N • Λ B (Hi (z m)) := by
  have b : Λ B f+Λ B (a 0)=
      N • (Λ B (Lo (z 0))+Λ B (Mid (z 0))+Λ B (Hi (z 0))) := by
    rw [←slab_read_add hν hg he hn hb cf (ca 0 (Nat.zero_le _))]
    exact (slab_read_interior hb (f:=Dt (z 0)) (y:=f+a 0) first).symm.trans
      (layer_balance hν hg he hn hb (z 0))
  have h (i : ℕ) (hi : i<m) :
      N • Λ B (Hi (z i))+Λ B (a (i+1))=
      N • (Λ B (Lo (z (i+1)))+Λ B (Mid (z (i+1)))+Λ B (Hi (z (i+1)))) := by
    have c : ContinuousOn (N • Hi (z i)) (Icc 0 B) := (layer_up_cont hν hg he (z i)).const_smul N
    rw [←slab_read_smul hν hg he hn,←slab_read_add hν hg he hn hb c (ca (i+1) hi)]
    exact (slab_read_interior hb (f:=Dt (z (i+1))) (y:=N • Hi (z i)+a (i+1))
      (step i hi)).symm.trans (layer_balance hν hg he hn hb (z (i+1)))
  have e := adjacent_read_sum N m (Λ B f) (fun i => Λ B (a i)) (fun i => Λ B (Lo (z i)))
    (fun i => Λ B (Mid (z i))) (fun i => Λ B (Hi (z i))) b h
  have t : (∑ i ∈ Finset.range m, Λ B (a i-N • Mid (z i)-N • Lo (z (i+1))))=
      ∑ i ∈ Finset.range m, (Λ B (a i)-N • Λ B (Mid (z i))-N • Λ B (Lo (z (i+1)))) := by
    refine sum_congr rfl (fun i hi => ?_)
    exact layer_return_read hν hg he hn hb (ca i (mem_range.mp hi).le) (z i) (z (i+1))
  rw [t,layer_error_read hν hg he hn hb (ca m le_rfl)]
  exact e

end
end SlabHeat3D
