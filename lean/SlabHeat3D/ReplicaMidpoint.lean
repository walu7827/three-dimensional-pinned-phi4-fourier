import SlabHeat3D.ReplicaPlane
namespace SlabHeat3D
open MeasureTheory Set
open scoped BigOperators ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "G" => gibbs n M ν g ε

def sampleMidpoint (z : Phase n M × Phase n M) : Field n M := fun i => (z.1.1 i+z.2.1 i)/2

include hν hg hε in
theorem original_midpoint_even_moment (k : ℕ) (i : Site n M) :
    Integrable (fun z => (sampleMidpoint z i)^(2*k)) ((G).prod G) ∧
      (∫ z,(sampleMidpoint z i)^(2*k) ∂(G).prod G)≤∫ x : Phase n M,x.1 i^(2*k) ∂G := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let r := 2*k
  let f := fun x : Phase n M => x.1 i^r
  have hf : Integrable f G := (gibbs_position_power_ibp hν hg hε i r).1
  have hc : ConvexOn ℝ univ (fun x : ℝ => x^r) := (show Even r from ⟨k,by dsimp only [r]; omega⟩).convexOn_pow
  have hJ (z : Phase n M × Phase n M) : sampleMidpoint z i^r≤(f z.1+f z.2)/2 := by
    have h := hc.2 (Set.mem_univ (z.1.1 i)) (Set.mem_univ (z.2.1 i)) (show 0≤(1:ℝ)/2 by norm_num) (show 0≤(1:ℝ)/2 by norm_num) (by norm_num)
    convert h using 1 <;> simp only [smul_eq_mul,sampleMidpoint,f] <;> ring
  have hmaj : Integrable (fun z : Phase n M × Phase n M => (f z.1+f z.2)/2) ((G).prod G) := ((hf.comp_fst G).add (hf.comp_snd G)).div_const _
  have hm : Measurable (fun z : Phase n M × Phase n M => sampleMidpoint z i^r) := by unfold sampleMidpoint; fun_prop
  have hi := hmaj.mono' hm.aestronglyMeasurable (ae_of_all _ (fun z => (Real.norm_of_nonneg (show 0≤sampleMidpoint z i^r by dsimp only [r]; rw [pow_mul]; positivity)).le.trans (hJ z)))
  refine ⟨hi,(integral_mono hi hmaj hJ).trans_eq ?_⟩
  rw [integral_div,integral_add (hf.comp_fst G) (hf.comp_snd G),integral_fun_fst,integral_fun_snd]
  simp [f,r]

include hν hg hε in
/-- Midpoint coefficients of the original plane potential, averaged in
the actual product of two independently normalized full Gibbs laws. -/
theorem original_midpoint_plane_coefficients (hε1 : ε≤1) (j : Fin n) :
    let V := layerPotential (M:=M) ν g ε (planeWeight j)
    let C := fun z : Phase n M × Phase n M => ∑ i,(|fderiv ℝ V (sampleMidpoint z) (Pi.single i 1)/ν^2|+|planeWeight j i.1*sampleMidpoint z i|)^2
    Integrable C ((G).prod G) ∧
      (∫ z,C z ∂(G).prod G)≤(Fintype.card (Site n M):ℝ)*
      (2*((8*ν^4+384*g^2)/ν^2+120/(ν^2)^3)/(ν^2)^2+1/(2*ν^2)) := by
  let V := layerPotential (M:=M) ν g ε (planeWeight j)
  let q := fun (k : ℕ) (z : Phase n M × Phase n M) => ∑ i,sampleMidpoint z i^k
  let C := fun z : Phase n M × Phase n M => ∑ i,(|fderiv ℝ V (sampleMidpoint z) (Pi.single i 1)/ν^2|+|planeWeight j i.1*sampleMidpoint z i|)^2
  let A := 8*ν^4+384*g^2
  let N : ℝ := Fintype.card (Site n M)
  let b := 2/(ν^2)^2
  have hb : 0≤b := by dsimp [b]; positivity
  have hA : 0≤A := by dsimp [A]; positivity
  have hf (k : ℕ) : Integrable (q (2*k)) ((G).prod G) := integrable_finset_sum _ (fun i _ => (original_midpoint_even_moment hν hg hε k i).1)
  have hq (k : ℕ) : (ν^2)^k*(∫ z,q (2*k) z ∂(G).prod G)≤N*(∏ l ∈ Finset.range k,((2*l:ℕ)+1:ℝ)) := by
    have h := Finset.sum_le_sum (s:=(Finset.univ : Finset (Site n M))) (fun i _ => (mul_le_mul_of_nonneg_left (original_midpoint_even_moment hν hg hε k i).2 (pow_nonneg (sq_nonneg ν) k)).trans (gibbs_site_even_moment hν hg hε k i))
    dsimp only [q,N]; rw [integral_finset_sum _ (fun i _ => (original_midpoint_even_moment hν hg hε k i).1)]
    simpa only [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h
  have hq2 : (∫ z,q 2 z ∂(G).prod G)≤N/ν^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hν)).mpr; simpa [Finset.prod_range_succ,mul_comm] using hq 1
  have hq6 : (∫ z,q 6 z ∂(G).prod G)≤15*N/(ν^2)^3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have e : (∏ l ∈ Finset.range 3,((2*l:ℕ)+1:ℝ))=15 := by norm_num [Finset.prod_range_succ]
    have h := hq 3; rw [e] at h; simpa only [mul_comm] using h
  have he : ε^2≤1 := by nlinarith only [mul_le_mul hε1 hε1 hε zero_le_one]
  have hbound (z) : C z ≤ b*(A*q 2 z+8*q 6 z)+q 2 z/2 := by
    let s := sampleMidpoint z
    let D := fun i => fderiv ℝ V s (Pi.single i 1)
    have hs (i : Site n M) : (|D i/ν^2|+|planeWeight j i.1*s i|)^2≤b*(D i)^2+(s i)^2/2 := by
      have h := sq_nonneg (|D i/ν^2|-|planeWeight j i.1*s i|)
      have ht : planeWeight j i.1^2=(1:ℝ)/4 := by unfold planeWeight; split_ifs <;> norm_num
      rw [add_sq]; rw [sub_sq] at h
      simp only [sq_abs,div_pow,mul_pow,ht] at h ⊢
      calc
        _≤2*((D i)^2/(ν^2)^2)+(s i)^2/2 := by linarith only [h]
        _=_ := by dsimp only [b]; ring
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div] at h
    have hD := plane_position_gradient_bound ν g ε j (s,0)
    change (∑ i,D i^2)≤A*q 2 z+8*ε^2*q 6 z at hD
    have h6 : 0≤q 6 z := by dsimp [q]; positivity
    have hb' := mul_le_mul_of_nonneg_right he h6
    have hD' : (∑ i,D i^2)≤A*q 2 z+8*q 6 z := by linarith only [hD,hb']
    apply h.trans; exact add_le_add (mul_le_mul_of_nonneg_left hD' hb) le_rfl
  have hV : ContDiff ℝ ∞ V := by unfold V layerPotential; fun_prop
  have hs : Continuous (sampleMidpoint (n:=n) (M:=M)) := by unfold sampleMidpoint; fun_prop
  have hm : Measurable C := by
    apply Finset.measurable_sum; intro i _
    exact (((((hV.fderiv_right (m:=∞) (by simp)).continuous.comp hs).clm_apply continuous_const).div_const (ν^2)).abs.add
      ((continuous_const.mul ((continuous_apply i).comp hs)).abs)).pow 2 |>.measurable
  have h2 : Integrable (q 2) ((G).prod G) := hf 1
  have h6 : Integrable (q 6) ((G).prod G) := hf 3
  have hab : Integrable (fun z => A*q 2 z+8*q 6 z) ((G).prod G) := (h2.const_mul A).add (h6.const_mul 8)
  have hmaj := (hab.const_mul b).add (h2.div_const 2)
  have hi : Integrable C ((G).prod G) := hmaj.mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun z => (Real.norm_of_nonneg (show 0≤C z by dsimp [C]; positivity)).le.trans (hbound z)))
  refine ⟨hi,(integral_mono hi hmaj hbound).trans ?_⟩
  change (∫ z,b*(A*q 2 z+8*q 6 z)+q 2 z/2 ∂(G).prod G)≤_
  rw [integral_add (hab.const_mul b) (h2.div_const 2),integral_const_mul,integral_add (h2.const_mul A) (h6.const_mul 8),integral_const_mul,integral_const_mul,integral_div]
  have hu := add_le_add (mul_le_mul_of_nonneg_left hq2 hA) (mul_le_mul_of_nonneg_left hq6 (by norm_num : (0:ℝ)≤8))
  apply (add_le_add (mul_le_mul_of_nonneg_left hu hb) (div_le_div_of_nonneg_right hq2 (by norm_num : (0:ℝ)≤2))).trans_eq
  dsimp only [b,A,N]; ring

end
end SlabHeat3D
