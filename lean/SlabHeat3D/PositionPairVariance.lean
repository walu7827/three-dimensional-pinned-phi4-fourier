import SlabHeat3D.ReplicaTransport
namespace SlabHeat3D
open MeasureTheory Set
open scoped BigOperators ENNReal ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

def planePositionCoeff (ν g ε : ℝ) (j : Fin n) (s : Field n M) :=
  ∑ i,(|fderiv ℝ (layerPotential ν g ε (planeWeight j)) s (Pi.single i 1)/ν^2|+|planeWeight j i.1*s i|)^2

private theorem coeff_nonneg (ν g ε : ℝ) (j : Fin n) (s : Field n M) : 0≤planePositionCoeff ν g ε j s := by
  unfold planePositionCoeff; positivity

private theorem coeff_continuous (ν g ε : ℝ) (j : Fin n) : Continuous (planePositionCoeff (M:=M) ν g ε j) := by
  have hV : ContDiff ℝ ∞ (layerPotential (M:=M) ν g ε (planeWeight j)) := by unfold layerPotential; fun_prop
  unfold planePositionCoeff; apply continuous_finset_sum; intro i _
  have d : Continuous (fun s : Field n M => fderiv ℝ (layerPotential ν g ε (planeWeight j)) s (Pi.single i 1)) := (hV.fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const
  exact (((d.div_const (ν^2)).abs).add ((continuous_const.mul (continuous_apply i)).abs)).pow 2

private theorem half_difference_integrable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (j : Fin n) (s : Field n M) :
    let V := layerPotential ν g ε (planeWeight j)
    Integrable (fun r : Field n M => ((V (s+r)-V (s-r))/2)^2*replicaWeight ν g ε s r) := by
  let W := replicaWeight ν g ε s
  let a := fun i => fderiv ℝ (layerPotential ν g ε (planeWeight j)) s (Pi.single i 1)
  let b := fun i : Site n M => planeWeight j i.1*s i*ε
  let U := fun i (r : Field n M) => a i*r i+b i*r i^3
  have hi (i j) : Integrable (fun r => U i r*U j r*W r) := by
    let f := fun (k l : ℕ) r => (r i^k*r j^l)*W r
    have hf (k l : ℕ) : Integrable (f k l) := replica_two_powers_integrable hν hg hε s i j k l
    have H := ((((hf 1 1).const_mul (a i*a j)).add ((hf 1 3).const_mul (a i*b j))).add ((hf 3 1).const_mul (b i*a j))).add ((hf 3 3).const_mul (b i*b j))
    apply H.congr; apply ae_of_all; intro r; dsimp [f,U]; ring
  have hi' := integrable_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => hi i j
  apply hi'.congr; apply ae_of_all; intro r
  dsimp only; rw [original_plane_replica_difference]
  change (∑ i,∑ j,U i r*U j r*W r)=(∑ i,U i r)^2*W r
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]

/-- Integrate the fixed-midpoint estimate in the true product of the two
normalized interacting Gibbs laws. Both position copies and their common
midpoint retain their actual measures throughout. -/
theorem physical_potential_pair_bound {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g)
    (hε : 0≤ε) (hε1 : ε≤1) (j : Fin n) :
    let V := layerPotential ν g ε (planeWeight j)
    let G := gibbs n M ν g ε
    let K := (ν^2+3/(2*ν^2))/2
    (∫ z : Phase n M × Phase n M,((V z.1.1 - V z.2.1)/2)^2 ∂G.prod G)≤
      K*((Fintype.card (Site n M):ℝ)*(2*((8*ν^4+384*g^2)/ν^2+120/(ν^2)^3)/(ν^2)^2+1/(2*ν^2))) := by
  let V := layerPotential (M:=M) ν g ε (planeWeight j)
  let C := planePositionCoeff (M:=M) ν g ε j
  let K := (ν^2+3/(2*ν^2))/2
  let G := gibbs n M ν g ε
  letI : IsProbabilityMeasure G := gibbs_probability hν hg hε
  let Q := slabPositions n M ν g ε
  let L := fun z : Phase n M => ((V z.1-V z.2)/2)^2
  let R := fun z : Phase n M => K*C ((toReplica n M z).1)
  let π := Prod.map (Prod.fst (α:=Field n M) (β:=Field n M)) (Prod.fst (α:=Field n M) (β:=Field n M))
  have hK : 0≤K := by dsimp [K]; positivity
  have hL0 (z) : 0≤L z := sq_nonneg _
  have hR0 (z) : 0≤R z := mul_nonneg hK (coeff_nonneg ..)
  have hV : Continuous V := by unfold V layerPotential; fun_prop
  have hL : Measurable L := ((((hV.comp continuous_fst).sub (hV.comp continuous_snd)).div_const 2).pow 2).measurable
  have hR : Measurable R := (continuous_const.mul ((coeff_continuous ν g ε j).comp (continuous_fst.comp (toReplica n M).toContinuousLinearEquiv.continuous))).measurable
  have hΩ : MeasurePreserving π (G.prod G) (Q.prod Q) := (original_position_projection hν hg hε).prod (original_position_projection hν hg hε)
  have hInt (s : Field n M) : (∫⁻ r : Field n M,ENNReal.ofReal (replicaWeight ν g ε s r)*ENNReal.ofReal (L (s+r,s-r)))≤
      ∫⁻ r : Field n M,ENNReal.ofReal (replicaWeight ν g ε s r)*ENNReal.ofReal (R (s+r,s-r)) := by
    let w := replicaWeight ν g ε s
    have hw0 (r : Field n M) : 0≤w r := (Real.exp_pos _).le
    have hw : Integrable w := by simpa [w] using replica_two_powers_integrable hν hg hε s (Classical.arbitrary (Site n M)) (Classical.arbitrary (Site n M)) 0 0
    have hr (r : Field n M) : R (s+r,s-r)=K*C s := by
      change K*C ((toReplica n M) ((toReplica n M).symm (s,r))).1=_; rw [LinearEquiv.apply_symm_apply]
    have hleft : Integrable (fun r => w r*L (s+r,s-r)) := by
      simpa only [w,L,V,mul_comm] using half_difference_integrable hν hg hε j s
    have hright : Integrable (fun r => w r*R (s+r,s-r)) := by simp_rw [hr]; exact hw.mul_const _
    change (∫⁻ r : Field n M,ENNReal.ofReal (w r)*ENNReal.ofReal (L (s+r,s-r)))≤∫⁻ r : Field n M,ENNReal.ofReal (w r)*ENNReal.ofReal (R (s+r,s-r))
    have hmul (r : Field n M) (x : ℝ) : ENNReal.ofReal (w r)*ENNReal.ofReal x=ENNReal.ofReal (w r*x) := (ENNReal.ofReal_mul (hw0 r)).symm
    simp_rw [hmul]
    rw [←ofReal_integral_eq_lintegral_ofReal hleft (ae_of_all _ fun r => mul_nonneg (hw0 r) (hL0 _)),
      ←ofReal_integral_eq_lintegral_ofReal hright (ae_of_all _ fun r => mul_nonneg (hw0 r) (hR0 _))]
    apply ENNReal.ofReal_le_ofReal
    have hh := original_plane_replica_bound hν hg hε hε1 j s
    simp_rw [hr]; rw [integral_mul_const]
    have hs : (∫ r,w r)=replicaPartition ν g ε s := rfl
    rw [hs]; convert hh using 1
    · apply integral_congr_ae; apply ae_of_all; intro r; exact mul_comm _ _
    · dsimp only [K,C,planePositionCoeff]; ring
  have hpair : (∫⁻ z,ENNReal.ofReal (L z) ∂Q.prod Q)≤∫⁻ z,ENNReal.ofReal (R z) ∂Q.prod Q := by
    rw [original_replica_transport hν hg hε _ hL.ennreal_ofReal,original_replica_transport hν hg hε _ hR.ennreal_ofReal]
    exact mul_le_mul_right (lintegral_mono (fun s => mul_le_mul_right (hInt s) _)) _
  have hfull : (∫⁻ z,ENNReal.ofReal (L (π z)) ∂G.prod G)≤∫⁻ z,ENNReal.ofReal (R (π z)) ∂G.prod G := by
    simpa only [hΩ.lintegral_comp hL.ennreal_ofReal,hΩ.lintegral_comp hR.ennreal_ofReal] using hpair
  have hM := original_midpoint_plane_coefficients (M:=M) hν hg hε hε1 j
  have he (z : Phase n M × Phase n M) : R (π z)=K*C (sampleMidpoint z) := by
    change K*C (((2:ℝ)⁻¹) • (z.1.1+z.2.1))=_
    congr 2; ext i; dsimp [sampleMidpoint]; ring
  have hRI : Integrable (fun z => R (π z)) (G.prod G) := by simp_rw [he]; exact hM.1.const_mul K
  rw [←ofReal_integral_eq_lintegral_ofReal hRI (ae_of_all _ (fun z => hR0 _))] at hfull
  have hN := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfull
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun z => hR0 (π z))),
    ←integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun z => hL0 (π z))) (hL.comp hΩ.measurable).aestronglyMeasurable] at hN
  simp_rw [he] at hN; rw [integral_const_mul] at hN
  exact hN.trans (mul_le_mul_of_nonneg_left hM.2 hK)

end
end SlabHeat3D
