import SlabHeat3D.Slice194CrossPhysical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {l : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
open Fin.CommRing
open scoped Matrix.Norms.L2Operator
local notation "B₀" => energyDriftMatrix U
local notation "H₀" => harmonicAction U
local notation "T₀" => tailForm (energyDriftMatrix U)
local notation "J₀" => ((l+1:ℕ):ℂ)

def tailMain194 (K : X) (i : J) :=
  pairAction194 U γ (headSlices K i)-headSlices K i+tailApprox U⁻¹ ε K i

/-- Before left multiplication by the inverse in (175). -/
def front194 (K : X) :=
  (∑ h,slicedPair194 U γ h K)-H₀ K+diagonalDriftApprox U U⁻¹ ε K

theorem insert_pair194 (h : Fin (l+1)) {K : X} (hk : ∀ σ t,K (slotPerm σ t)=K t)
    (i : J) (t : Fin l → J) :
    slicedPair194 U γ h K (insertLeg h i t)=
      ∑ r,(B₀ r i:ℂ)*pairAction194 U γ (headSlices K r) t := by
  have e : insertLeg h i t ∘ h.succAbove=t := by funext j; exact insert_other _ _ _ _
  rw [slicedPair194,insert_same,e]
  simp only [pairAction194,drift_insert U h hk,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun y _ => by unfold headSlices; ring

theorem front_pair194 {H K : X} (hh : ∀ σ t,H (slotPerm σ t)=H t)
    (hk : ∀ σ t,K (slotPerm σ t)=K t) :
    (∑ x,conj (H x)*front194 p a s K x)=J₀*T₀ (headSlices H) (tailMain194 p a s K) := by
  let f := fun h x => slicedPair194 U γ h K x-driftLeg U h K x+markedDrift U U⁻¹ ε h K x
  have e (h i t) : f h (insertLeg h i t)=∑ r,(B₀ r i:ℂ)*tailMain194 p a s K r t := by
    simp only [f,insert_pair194 p a s h hk,drift_insert U h hk,marked_drift_insert U U⁻¹ ε h hk,
      tailMain194,Pi.add_apply,Pi.sub_apply,headSlices,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  have w (h) : (∑ x,conj (H x)*f h x)=T₀ (headSlices H) (tailMain194 p a s K) := by
    rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => J) h),Fintype.sum_prod_type]
    change (∑ i,∑ t,conj (H (insertLeg h i t))*f h (insertLeg h i t))=_
    simp_rw [insert_symmetric hh,e,mul_sum]
    rw [tailForm,sum_comm (s:=(univ : Finset J)) (f:=fun r i =>
      (B₀ r i:ℂ)*(∑ t,conj (headSlices H i t)*tailMain194 p a s K r t))]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  have eq (x) : front194 p a s K x=∑ h,f h x := by
    simp only [front194,Pi.add_apply,Pi.sub_apply,sum_apply,harmonicAction,
      diagonal_as_marked,f,sum_add_distrib,sum_sub_distrib]
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end SlabHeat3D.EulerSum
