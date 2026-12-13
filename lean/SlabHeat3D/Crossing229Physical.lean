import SlabHeat3D.Crossing229Forms
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "C" => hartreeProfile n M hν zero_le_one he hs
local notation "Y" => hartreeState U U⁻¹

theorem storage_read229 :
    reads229 (n:=n) (M:=M) U (storageMat229 U) (storage229 ν ε C) := by
  intro x
  let z := fun i : I => x (.inl i)
  let p := fun i : I => x (.inr i)
  let q := U⁻¹ *ᵥ z
  have k : U *ᵥ z=K *ᵥ q := by
    rw [←physical_energy_root_square]
    dsimp only [q]
    rw [mulVec_mulVec,Matrix.mul_assoc,(physical_energy_root_inverse hν zero_le_one he hs).2.1,
      Matrix.mul_one]
  have w : potential229 ν ε C q q=
      (fun i : I => weight229 i.1*q i) ⬝ᵥ (K *ᵥ q)-flow229 q q/n := by
    have h := work229 ν ε C q q
    rw [sub_eq_iff_eq_add] at h
    rw [h,neg_div,add_comm]
    rfl
  have u : (fun i : I => weight229 i.1*p i) ⬝ᵥ p=∑ i : I,weight229 i.1*p i^2 := by
    simp only [dotProduct,pow_two,mul_assoc]
  rw [store_pair229,add_self_div_two]
  simp only [storeForm229,q_real229,p_row229,bond_real229,layer_real229]
  change (((fun i : I => weight229 i.1*p i) ⬝ᵥ p:ℝ):ℂ)+
    ((((fun i : I => weight229 i.1*q i) ⬝ᵥ (U *ᵥ z):ℝ):ℂ)-(flow229 q q:ℂ)/n)=
      2*(storage229 ν ε C q p:ℂ)
  rw [k,u,storage229,w]
  push_cast
  ring

/-- R25 (229) and (230), with no assumptions on the two volume tests. -/
theorem harmonic_trace229 (hn : 0<n) {T : ℝ} (ht : 0<T) :
    harmonicFlux233 (M:=M) U T=volumeFlux232 n
      (fun t => reversedQuadraticTrace (bracket230 U t) (storageMat229 U))
      (fun t => reversedQuadraticTrace (bracket230 U t) (currentMat229 U)) T := by
  rw [harmonic_balance229 hν he hs hn ht,volumeFlux232,volumeFlux232,
    trace229 hν he hs (storage_read229 hν he hs) ht.le]
  congr 3
  apply intervalIntegral.integral_congr
  intro s h
  rw [Set.uIcc_of_le ht.le] at h
  exact (trace229 hν he hs (flow_read229 U) h.1).symm

end
end SlabHeat3D
