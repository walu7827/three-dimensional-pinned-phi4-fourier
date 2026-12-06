import SlabHeat3D.ComplexThreeBound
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

variable {X : Type*} [Fintype X]

omit [Fintype X] in
theorem signal_energy_integrable {b : X → Site n M → ℝ → ℂ}
    (hb : ∀ v i,MemLp (b v i) 2 μ) (v : X) :
    Integrable (fun t => cMass (fun i => b v i t)) μ :=
  integrable_finset_sum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (hb v i).aestronglyMeasurable).mp (hb v i)

/-- The remaining Hilbert space is fixed. Its labels include the
reading site when the two marked legs are inherited. -/
theorem three_free_bound (hR : 0<R) {C : ℝ} (hc : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {b : X → Site n M → ℝ → ℂ} (hb : ∀ v i,MemLp (b v i) 2 μ) :
    (∑ v,cMass (fun x => ∫ s,threeSignal U (b v) x s ∂μ))≤
      12*(C*(1/ν^2)^2)*(∫ s,∑ v,cMass (fun i => b v i s) ∂μ) := by
  rw [integral_finset_sum _ (fun v _ => signal_energy_integrable hb v),mul_sum]
  exact sum_le_sum fun v _ => complex_three_bound hν hg he hs hR hc decay (hb v)

/-- Split off just the three new coordinates, retaining the reading
site among the free labels. This is a reindexing of the entire mass. -/
theorem read_three_mass (f : ((Fin (d+3) → J) × I) → ℂ) :
    cMass f=∑ z : (Fin d → J) × I,cMass (fun x : J × J × J =>
      f (slotCons x.1 (slotCons x.2.1 (slotCons x.2.2 z.1)),z.2)) := by
  unfold cMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [sum_comm,sum_comm (s:=(univ : Finset (Fin d → J)))]
  apply sum_congr rfl; intro j _
  rw [sum_slot_head]
  simp_rw [sum_slot_head (k:=d+1),sum_slot_head (k:=d)]
  rw [sum_comm (s:=(univ : Finset (Fin d → J)))]
  simp only [Fintype.sum_prod_type]
end
end SlabHeat3D
