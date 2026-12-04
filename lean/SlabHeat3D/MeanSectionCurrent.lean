import SlabHeat3D.PlaneFluctuation
import Mathlib.Order.Interval.Finset.Fin

namespace SlabHeat3D
open Set MeasureTheory
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Storage is linear in the layer weights, with each normal bond split
equally between its two adjacent layers. -/
def layerStorageMap (ν g ε : ℝ) (x : Phase n M) : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ where
  toFun a := (∑ i,a i.1*(x.2 i^2/2))+layerPotential ν g ε a x.1
  map_add' a b := by
    dsimp [layerPotential]
    simp only [add_mul]
    simp_rw [show ∀ v w y z : ℝ,(v+w+(y+z))/2=(v+y)/2+(w+z)/2 by intros; ring]
    simp only [add_mul,Finset.sum_add_distrib,mul_add]; ring
  map_smul' c a := by
    dsimp [layerPotential]
    simp_rw [←mul_add,show ∀ y : ℝ,c*y/2=c*(y/2) by intro; ring,mul_assoc]
    simp_rw [←Finset.mul_sum]; ring

/-- Averaging every actual measuring plane produces the affine ownership
profile 1/2 minus the layer index divided by the number of axial bonds. -/
theorem average_plane_weight (hn : 0<n) (i : Fin (n+1)) :
    (∑ j : Fin n,planeWeight j i)/(n:ℝ)=1/2-(i.val:ℝ)/(n:ℝ) := by
  have hcount : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card=i.val := by
    by_cases hi : i.val < n
    · let k : Fin n := ⟨i.val,hi⟩
      have e : Finset.univ.filter (fun j : Fin n => j.val < i.val)=Finset.Iio k := by ext j; simp [k,Fin.lt_def]
      rw [e,Fin.card_Iio]
    · have e : i.val=n := by omega
      simp [e]
  have hw (j : Fin n) : planeWeight j i=(1/2:ℝ)-(if j.val < i.val then 1 else 0) := by
    unfold planeWeight; split_ifs <;> first | omega | norm_num
  simp_rw [hw]; rw [Finset.sum_sub_distrib]
  have hc : (∑ j : Fin n, if j.val < i.val then (1:ℝ) else 0)=(i.val:ℝ) := by
    rw [←Finset.sum_filter]; simp [hcount]
  rw [hc]; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [ne_of_gt (Nat.cast_pos.mpr hn : (0:ℝ)<n)]

theorem average_plane_storage (hn : 0<n) (ν g ε : ℝ) (x : Phase n M) :
    (∑ j : Fin n,planeStorage ν g ε j x)/(n:ℝ)=
      layerStorageMap ν g ε x (fun i => 1/2-(i.val:ℝ)/(n:ℝ)) := by
  let L := layerStorageMap ν g ε x
  have hw : (n:ℝ)⁻¹ • (∑ j : Fin n,planeWeight j)=(fun i => (1/2:ℝ)-(i.val:ℝ)/(n:ℝ)) := by
    ext i
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rw [←average_plane_weight hn]; ring
  change (∑ j,L (planeWeight j))/(n:ℝ)=L _
  rw [←hw,map_smul,map_sum]; simp only [smul_eq_mul]; ring

/-- Round 25, equation (228), for the original interacting microscopic
slab. Both storage endpoints and the full body current are retained. -/
theorem physical_mean_section_storage {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (hn : 0<n) (T : ℝ≥0) (d : ℝ) (z : PreparedSample n M) :
    let X := microPath ν g ε d z
    let E := fun x : Phase n M => layerStorageMap ν g ε x (fun i => 1/2-(i.val:ℝ)/(n:ℝ))
    recordQ ν g ε T X=E (X T)-E (X 0)+(1/(n:ℝ))*∫ t in (0:ℝ)..T,∑ j : Fin n,sectionCurrent g (X t).1 (X t).2 j := by
  let X := microPath ν g ε d z
  let Q := recordQ ν g ε T X
  let J := fun (j : Fin n) t => sectionCurrent g (X t).1 (X t).2 j
  have hc : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  have hJ (j) : Continuous (J j) := by
    have h : Continuous (fun v : Phase n M => sectionCurrent g v.1 v.2 j) := by unfold sectionCurrent; fun_prop
    exact h.comp hc
  have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (j : Fin n) _ => physical_plane_storage_identity hν hg hε j T d z)
  change (∑ j : Fin n,(Q-(∫ t in (0:ℝ)..T,J j t)))=∑ j : Fin n,(planeStorage ν g ε j (X T)-planeStorage ν g ε j (X 0)) at e
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  rw [← intervalIntegral.integral_finset_sum (fun j _ => (hJ j).intervalIntegrable ..)] at e
  change Q=layerStorageMap ν g ε (X T) (fun i => 1/2-(i.val:ℝ)/(n:ℝ))-layerStorageMap ν g ε (X 0) (fun i => 1/2-(i.val:ℝ)/(n:ℝ))+(1/(n:ℝ))*∫ t in (0:ℝ)..T,∑ j,J j t
  rw [←average_plane_storage hn ν g ε (X T),←average_plane_storage hn ν g ε (X 0)]
  field_simp [ne_of_gt (Nat.cast_pos.mpr hn : (0:ℝ)<n)]; linarith only [e]

end
end SlabHeat3D
