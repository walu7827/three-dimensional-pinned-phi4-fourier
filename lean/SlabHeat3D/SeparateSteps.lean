import SlabHeat3D.RowTranslation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

private theorem distinct_residue (a b : ℤ) {d : ℕ} (h : (a-b).natAbs<d)
    (e : (a:ZMod d)=(b:ZMod d)) : a=b := by
  have z : ((a-b:ℤ):ZMod d)=0 := by rw [Int.cast_sub,e,sub_self]
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z) (by simpa using h))

theorem wrap_separates (hm : Tendsto m atTop atTop) (a b : RelativeStep) :
    ∀ᶠ n in atTop,wrapStep n (m n) a=wrapStep n (m n) b ↔ a=b := by
  filter_upwards [eventually_gt_atTop (a.1-b.1).natAbs,
    hm.eventually (eventually_gt_atTop (a.2.1-b.2.1).natAbs),
    hm.eventually (eventually_gt_atTop (a.2.2-b.2.2).natAbs)] with n h i j
  refine ⟨fun e => ?_,congrArg _⟩
  obtain ⟨x,y,z⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  have k := congrArg (ZMod.finEquiv (n+1)) x
  rw [map_intCast,map_intCast] at k
  exact Prod.ext (distinct_residue _ _ (h.trans (Nat.lt_succ_self _)) k)
    (Prod.ext (distinct_residue _ _ i y) (distinct_residue _ _ j z))

theorem wrap_injective (hm : Tendsto m atTop atTop) (H : Finset RelativeStep) :
    ∀ᶠ n in atTop,Set.InjOn (wrapStep n (m n)) H := by
  have h : ∀ᶠ n in atTop,∀ a ∈ H,∀ b ∈ H,
      wrapStep n (m n) a=wrapStep n (m n) b ↔ a=b :=
    H.eventually_all.mpr fun a _ => H.eventually_all.mpr fun b _ => wrap_separates hm a b
  exact h.mono fun _ p _ ha _ hb => (p _ ha _ hb).mp

end
end SlabHeat3D
