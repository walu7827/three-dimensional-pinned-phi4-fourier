import SlabHeat3D.InheritedTimeCost
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
local notation "V" => slabVolume n M

theorem layer_exponential (B : Mat) (R : ℝ) (w : ℝ → ℂ) (K : ComplexSlots J (k+1)) :
    layerIntegral B R w K=
      ∫ t in Icc (0:ℝ) R,w t • NormedSpace.exp (t • harmonicOperator B k) K := by
  simp only [layerIntegral,propagate_exponential]

theorem permuted_layer_read (B : Mat) {w : ℝ → ℂ} (hw : MemLp w 2 μ) (K : ComplexSlots J k)
    (p : Equiv.Perm (Fin k)) (h : ℝ) (e : MarkLayout k d) (c : Fin 2 → Bool) :
    timedRead B h (e.trans p) c (layerIntegral B R w (K ∘ slotPerm p))=
      timedRead B h e c (layerIntegral B R w K) := by
  funext z
  rw [layer_read B hw,layer_read B hw]
  apply integral_congr_ae; filter_upwards with t
  rw [propagate_perm,timed_read_perm,Equiv.trans_assoc,Equiv.self_trans_symm,Equiv.trans_refl]
end
end SlabHeat3D
