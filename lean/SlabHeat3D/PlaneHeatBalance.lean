import SlabHeat3D.SectionStorage

namespace SlabHeat3D
open Set MeasureTheory
open scoped NNReal Topology BigOperators ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

def siteForceWork (ν g ε : ℝ) (i : Site n M) (x : Phase n M) :=
  x.2 i*fderiv ℝ (potential ν g ε) x.1 (Pi.single i 1)

private theorem smoothV (ν g ε : ℝ) : ContDiff ℝ ∞ (potential (n:=n) (M:=M) ν g ε) := by unfold potential; fun_prop

theorem siteForceWork_continuous (ν g ε : ℝ) (i : Site n M) : Continuous (siteForceWork ν g ε i) := by
  apply ((continuous_apply i).comp continuous_snd).mul
  exact (((smoothV ν g ε).fderiv_right (m:=∞) (by simp)).continuous.comp continuous_fst).clm_apply continuous_const

def siteHeat (ν g ε : ℝ) (i : Site n M) (T : ℝ) (X : ℝ → Phase n M) :=
  ((X T).2 i^2-(X 0).2 i^2)/2 + ∫ r in (0:ℝ)..T,siteForceWork ν g ε i (X r)

def planeHeat (g : ℝ) (j : Fin n) (T : ℝ) (X : ℝ → Phase n M) :=
  ∫ t in (0:ℝ)..T,sectionCurrent g (X t).1 (X t).2 j

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

private theorem position_derivative (T : ℝ≥0) (d : ℝ) (z : PreparedSample n M) {t : ℝ} (ht : t ∈ Ico (0:ℝ) T) :
    HasDerivWithinAt (fun u => (microPath ν g ε d z u).1) (microPath ν g ε d z t).2 (Ici t) t := by
  have hd := (preparedState_record hν hg hε d T z).deriv_sub_drive (smooth_slabDrift ν g ε).continuous ht
  let A := ContinuousLinearMap.fst ℝ (Field n M) (Field n M)
  have h := A.hasFDerivAt.comp_hasDerivWithinAt t hd
  change HasDerivWithinAt (fun u => (microPath ν g ε d z u).1-(0-0)) _ _ _ at h
  simpa only [sub_self,sub_zero] using h

/-- Every interior site's record heat vanishes exactly. At these sites the
physical momentum itself is differentiable, even on a rough reservoir path. -/
theorem interior_site_heat_zero (T : ℝ≥0) (d : ℝ) (z : PreparedSample n M) (i : Site n M)
    (hl : i.1≠0) (hr : i.1≠Fin.last n) : siteHeat ν g ε i T (microPath ν g ε d z)=0 := by
  let X := microPath ν g ε d z
  let p := fun t => (X t).2 i
  let K := fun t => p t^2/2
  let W := fun t => siteForceWork ν g ε i (X t)
  have hc : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  have hp : Continuous p := (continuous_apply i).comp (continuous_snd.comp hc)
  have hK : Continuous K := (hp.pow 2).div_const 2
  have hW : Continuous W := (siteForceWork_continuous ν g ε i).comp hc
  have hder t (ht : t ∈ Ico (0:ℝ) T) : HasDerivWithinAt K (-W t) (Ioi t) t := by
    have hd := (preparedState_record hν hg hε d T z).deriv_sub_drive (smooth_slabDrift ν g ε).continuous ht
    let L : Phase n M →L[ℝ] ℝ := (ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))
    have h := L.hasFDerivAt.comp_hasDerivWithinAt t hd
    have he : HasDerivWithinAt p (-fderiv ℝ (potential ν g ε) (X t).1 (Pi.single i 1)) (Ici t) t := by
      change HasDerivWithinAt (fun u => (X u).2 i-((actualDrive d z u).2 i-(actualDrive d z 0).2 i)) ((slabDrift ν g ε (X t)).2 i) _ _ at h
      rw [← position_energy_direction ν g ε (X t).1 (X t).2 (Pi.single i 1)]
      simpa [p,actualDrive,bathKick,hl,hr,slabDrift,friction,positionD] using h
    have e := ((he.pow 2).div_const 2).mono (Ioi_subset_Ici_self (a:=t))
    convert e using 1; dsimp [K,W,siteForceWork,p]; ring
  have eqn := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le T.coe_nonneg hK.continuousOn
    (fun t ht => hder t ⟨ht.1.le,ht.2⟩) (hW.neg.intervalIntegrable ..)
  rw [intervalIntegral.integral_neg] at eqn
  change (p T^2-p 0^2)/2+∫ t in (0:ℝ)..T,W t=0
  dsimp only [K] at eqn; linarith only [eqn]

/-- The signed site heats at the two boundary layers recover exactly the
original measured net heat. Interior heats vanish on the same realization. -/
theorem plane_weighted_site_heat (j : Fin n) (T : ℝ≥0) (d : ℝ) (z : PreparedSample n M) :
    (∑ i : Site n M,planeWeight j i.1*siteHeat ν g ε i T (microPath ν g ε d z)) =
      recordQ ν g ε T (microPath ν g ε d z) := by
  let X := microPath ν g ε d z
  let H := fun i : Site n M => siteHeat ν g ε i T X
  have hn : 0<n := Nat.zero_lt_of_lt j.isLt
  have hne : (0 : Fin (n+1))≠Fin.last n := by intro e; have := congrArg Fin.val e; change 0=n at this; omega
  have hw0 : planeWeight j 0=1/2 := by simp [planeWeight]
  have hwN : planeWeight j (Fin.last n)= -(1/2) := by simp [planeWeight,not_le.mpr j.isLt]
  have eq (k : Fin (n+1)) (f : Face M) :
      planeWeight j k*H (k,f)=(if k=0 then H (k,f)/2 else 0)-(if k=Fin.last n then H (k,f)/2 else 0) := by
    by_cases a : k=0
    · subst k; simp [hne,hw0]; ring
    by_cases b : k=Fin.last n
    · subst k; simp [Ne.symm hne,hwN]; ring
    have hZ := interior_site_heat_zero hν hg hε T d z (k,f) a b
    change H (k,f)=0 at hZ; simp [a,b,hZ]
  have sh (l : Fin (n+1)) :
      (∑ k : Fin (n+1),∑ f : Face M,if k=l then H (k,f)/2 else 0)=(∑ f : Face M,H (l,f))/2 := by
    calc
      _ = ∑ k : Fin (n+1),if k=l then ∑ f : Face M,H (k,f)/2 else 0 := by
        apply Finset.sum_congr rfl; intro k _; by_cases hk : k=l <;> simp [hk]
      _ = _ := by simp [Finset.sum_div]
  change (∑ i : Site n M,planeWeight j i.1*H i)=_
  rw [Fintype.sum_prod_type]; simp_rw [eq,Finset.sum_sub_distrib]; rw [sh,sh]
  change (∑ f : Face M,H (0,f))/2-(∑ f : Face M,H (Fin.last n,f))/2=
    ((∑ f : Face M,H (0,f))-(∑ f : Face M,H (Fin.last n,f)))/2
  ring


omit hν hg hε in
private theorem total_weighted_work (ν g ε : ℝ) (j : Fin n) (x : Phase n M) :
    (∑ i,planeWeight j i.1*siteForceWork ν g ε i x)=
      fderiv ℝ (potential ν g ε) x.1 (fun i => planeWeight j i.1*x.2 i) := by
  let v := fun i : Site n M => planeWeight j i.1*x.2 i
  have he : (∑ i : Site n M,v i • (Pi.single i 1 : Field n M))=v := by
    classical
    ext i; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  change _=fderiv ℝ _ _ v
  conv_rhs => rw [←he]
  simp only [map_sum,map_smul,smul_eq_mul,v,siteForceWork,mul_assoc]

/-- In the original microscopic dynamics, on every realized bath path,
reservoir net heat differs from the integrated interior section current by
exactly the change in energy stored through that measuring plane. -/
theorem physical_plane_storage_identity (j : Fin n) (T : ℝ≥0) (d : ℝ) (z : PreparedSample n M) :
    let X := microPath ν g ε d z
    recordQ ν g ε T X-planeHeat g j T X=planeStorage ν g ε j (X T)-planeStorage ν g ε j (X 0) := by
  let X := microPath ν g ε d z
  let a := planeWeight j
  let V := layerPotential (M:=M) ν g ε a
  let W := fun r => V (X r).1
  let J := fun r => sectionCurrent g (X r).1 (X r).2 j
  let F := fun (i : Site n M) r => a i.1*siteForceWork ν g ε i (X r)
  let K := fun i (r:ℝ) => a i.1*((X r).2 i^2/2)
  let A := fun r => ∑ i,F i r
  have hc : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  have hV : ContDiff ℝ 1 V := by unfold V layerPotential; fun_prop
  have hW : Continuous W := hV.continuous.comp (continuous_fst.comp hc)
  have hF (i) : Continuous (F i) := continuous_const.mul ((siteForceWork_continuous ν g ε i).comp hc)
  have hA : Continuous A := continuous_finset_sum _ fun i _ => hF i
  have hJ : Continuous J := by
    have h : Continuous (fun x : Phase n M => sectionCurrent g x.1 x.2 j) := by unfold sectionCurrent; fun_prop
    exact h.comp hc
  have hd (r : ℝ) (hr : r ∈ Ioo (0:ℝ) T) : HasDerivWithinAt W (A r-J r) (Ioi r) r := by
    have hh := position_derivative hν hg hε T d z (t:=r) ⟨hr.1.le,hr.2⟩
    have he := ((hV.differentiable (by norm_num)) (X r).1).hasFDerivAt.comp_hasDerivWithinAt r hh
    have hwork := total_weighted_work ν g ε j (X r)
    have heq := plane_potential_current ν g ε j (X r).1 (X r).2
    change A r=_ at hwork
    have hp : fderiv ℝ V (X r).1 (X r).2=A r-J r := by dsimp only [V,a,J]; linarith only [hwork,heq]
    exact hp ▸ he.mono (Ioi_subset_Ici_self (a:=r))
  have ed := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le T.coe_nonneg hW.continuousOn hd ((hA.sub hJ).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable ..) (hJ.intervalIntegrable ..)] at ed
  have eK (i : Site n M) : a i.1*siteHeat ν g ε i T X = (K i T-K i 0)+∫ r in (0:ℝ)..T,F i r := by
    change a i.1*(((X T).2 i^2-(X 0).2 i^2)/2+∫ r in (0:ℝ)..T,siteForceWork ν g ε i (X r))=
      (a i.1*((X T).2 i^2/2)-a i.1*((X 0).2 i^2/2))+∫ r in (0:ℝ)..T,a i.1*siteForceWork ν g ε i (X r)
    rw [intervalIntegral.integral_const_mul]; ring
  have es := plane_weighted_site_heat hν hg hε j T d z
  change (∑ i,a i.1*siteHeat ν g ε i T X)=recordQ ν g ε T X at es
  simp_rw [eK] at es
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←intervalIntegral.integral_finset_sum (fun i _ => (hF i).intervalIntegrable ..)] at es
  change (∑ i,K i T)-(∑ i,K i 0)+(∫ r in (0:ℝ)..T,A r)=recordQ ν g ε T X at es
  change recordQ ν g ε T X-(∫ r in (0:ℝ)..T,J r)=((∑ i,K i T)+W T)-((∑ i,K i 0)+W 0)
  linarith only [es,ed]


end
end SlabHeat3D
