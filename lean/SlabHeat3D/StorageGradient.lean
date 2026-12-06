import SlabHeat3D.SiteDisplacementTail

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem spring_mono {F G : Site n M → Site n M → ℝ} (h : ∀ i j,F i j≤G i j) : springSum F≤springSum G := by
  apply add_le_add (Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun b _ => h _ _)))
  exact Finset.sum_le_sum fun i _ => add_le_add (h _ _) (h _ _)

private theorem spring_add (F G : Site n M → Site n M → ℝ) :
    springSum (fun i j => F i j+G i j)=springSum F+springSum G := by
  unfold springSum; simp only [Finset.sum_add_distrib]; ring

private theorem spring_scale (a : ℝ) (F : Site n M → Site n M → ℝ) :
    springSum (fun i j => a*F i j)=a*springSum F := by
  unfold springSum; simp only [mul_add,Finset.mul_sum]

/-- Discrete difference bound with all boundary and periodic multiplicities.
Each axial layer endpoint occurs at most twice and the transverse shifts
are permutations, even for transverse size one or two. -/
theorem slab_bond_square_le (v : Field n M) :
    springSum (fun i j => (v j-v i)^2)≤12*∑ i,v i^2 := by
  let A := fun (k : Fin (n+1)) => ∑ b : Face M,v (k,b)^2
  let S := ∑ i : Site n M,v i^2
  have he : S=∑ k,A k := Fintype.sum_prod_type _
  have hc : (∑ j : Fin n,A j.castSucc)≤S := by
    rw [he,Fin.sum_univ_castSucc]; apply le_add_of_nonneg_right; dsimp [A]; positivity
  have hs : (∑ j : Fin n,A j.succ)≤S := by
    rw [he,Fin.sum_univ_succ]; apply le_add_of_nonneg_left; dsimp [A]; positivity
  have shift (b : Face M) : (∑ i : Site n M,v (i.1,i.2+b)^2)=S :=
    (Equiv.prodCongr (Equiv.refl (Fin (n+1))) (Equiv.addRight b)).sum_comp (fun i => v i^2)
  have hy : (∑ i : Site n M,v (i.1,shiftY i.2)^2)=S := by
    have e (b : Face M) : b+(1,0)=shiftY b := by ext <;> simp [shiftY]
    simpa only [e] using shift ((1,0):Face M)
  have hz : (∑ i : Site n M,v (i.1,shiftZ i.2)^2)=S := by
    have e (b : Face M) : b+(0,1)=shiftZ b := by ext <;> simp [shiftZ]
    simpa only [e] using shift ((0,1):Face M)
  apply (spring_mono (F:=fun i j => (v j-v i)^2) (G:=fun i j => 2*(v i)^2+2*(v j)^2)
      (fun i j => by nlinarith only [sq_nonneg (v i+v j)])).trans
  unfold springSum
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  change 2*(∑ j : Fin n,A j.castSucc)+2*(∑ j : Fin n,A j.succ)+((2*S+2*_)+(2*S+2*_))≤12*S
  rw [hy,hz]; linarith only [hc,hs]

private theorem young {a : ℝ} (ha : |a|≤1) (b c : ℝ) (t : ℝ) (ht : 0<t) :
    a*b*c≤t*b^2+c^2/(4*t) := by
  have h : a*b*c≤|b| * |c| := by
    apply (le_abs_self _).trans; rw [abs_mul,abs_mul]; simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (abs_nonneg b)) (abs_nonneg c)
  apply h.trans
  have hep : 0≤4*t^2*b^2-4*t*|b| * |c|+c^2 := by
    have e := sq_nonneg (2*t*|b|-|c|)
    rw [show (2*t*|b|-|c|)^2=4*t^2*|b|^2-4*t*|b| * |c|+|c|^2 by ring,sq_abs,sq_abs] at e; exact e
  field_simp [ht.ne']; nlinarith only [hep]

private def dQ (ν g ε : ℝ) (j : Fin n) (x : Phase n M) (i : Site n M) :=
  fderiv ℝ (layerPotential ν g ε (planeWeight j)) x.1 (Pi.single i 1)

/-- A pointwise Euclidean gradient estimate for the position-dependent
part of the true plane storage. Its coefficients are independent of the cut
and the slab dimensions. -/
theorem plane_position_gradient_bound (ν g ε : ℝ) (j : Fin n) (x : Phase n M) :
    (∑ i,(fderiv ℝ (layerPotential ν g ε (planeWeight j)) x.1 (Pi.single i 1))^2)≤
      (8*ν^4+384*g^2)*(∑ i,x.1 i^2)+8*ε^2*(∑ i,x.1 i^6) := by
  let q := x.1
  let w := dQ ν g ε j x
  let a := planeWeight j
  have ha (i) : |a i|≤1 := by dsimp [a,planeWeight]; split_ifs <;> norm_num
  have hA (i l) : |(a i+a l)/2|≤1 := by
    rw [abs_div]; norm_num; linarith only [abs_add_le (a i) (a l),ha i,ha l]
  have wp : (∑ i,w i^2)=fderiv ℝ (layerPotential ν g ε a) q w := by
    have he : (∑ i : Site n M,w i • (Pi.single i 1 : Field n M))=w := by
      classical
      ext i; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_rhs => rw [←he]
    simp only [map_sum,map_smul,smul_eq_mul,sq]; rfl
  have hb (i) : a i.1*(ν^2*q i*w i+ε*q i^3*w i) ≤ 4*ν^4*q i^2+4*ε^2*q i^6+(1/8:ℝ)*w i^2 := by
    nlinarith only [young (ha i.1) (ν^2*q i) (w i) 4 (by norm_num),young (ha i.1) (ε*q i^3) (w i) 4 (by norm_num)]
  let E := fun (v : Field n M) i l => (v l-v i)^2
  have hE (i l : Site n M) : g*((a i.1+a l.1)/2)*(q l-q i)*(w l-w i) ≤
      16*g^2*E q i l+(1/64:ℝ)*E w i l := by
    dsimp only [E]; nlinarith only [young (hA i.1 l.1) (g*(q l-q i)) (w l-w i) 16 (by norm_num)]
  have he := spring_mono hE
  rw [spring_add (fun i l => 16*g^2*E q i l) (fun i l => (1/64:ℝ)*E w i l),spring_scale,spring_scale] at he
  have hp := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hp
  have hh := layerPotential_work_explicit ν g ε a q w; rw [←wp] at hh
  have hq := slab_bond_square_le q; have hw := slab_bond_square_le w
  change springSum (E q)≤_ at hq; change springSum (E w)≤_ at hw
  change (∑ i,w i^2)≤(8*ν^4+384*g^2)*(∑ i,q i^2)+8*ε^2*(∑ i,q i^6)
  nlinarith only [hh,hp,he,mul_le_mul_of_nonneg_left hq (by positivity : 0≤16*g^2),hw,show 0≤∑ i,w i^2 by positivity]


/-- The Euclidean coordinate derivatives appearing in the Gibbs variance
estimate, evaluated on the original weighted kinetic and potential energy. -/
theorem planeStorage_partials (ν g ε : ℝ) (j : Fin n) (x : Phase n M) (i : Site n M) :
    positionD i (planeStorage ν g ε j) x=fderiv ℝ (layerPotential ν g ε (planeWeight j)) x.1 (Pi.single i 1) ∧
      momentumD i (planeStorage ν g ε j) x=planeWeight j i.1*x.2 i := by
  let a := planeWeight j
  let V := layerPotential (M:=M) ν g ε a
  let L := fun (l : Site n M) => (ContinuousLinearMap.proj (R:=ℝ) l).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))
  have hV : DifferentiableAt ℝ V x.1 := by unfold V layerPotential; fun_prop
  have h (l : Site n M) := (((L l).hasFDerivAt (x:=x)).pow 2).const_mul (a l.1/2)
  have hk := HasFDerivAt.fun_sum (u:=Finset.univ) (fun l _ => h l)
  have hv := hV.hasFDerivAt.comp x (@hasFDerivAt_fst ℝ _ (Field n M) _ _ (Field n M) _ _ x)
  have he := hk.add hv
  have eq : planeStorage ν g ε j=(fun y : Phase n M => ∑ l,(a l.1/2)*(L l y)^2)+(V ∘ Prod.fst) := by
    funext y; change (∑ l,a l.1*(y.2 l^2/2))+_=(∑ l,(a l.1/2)*y.2 l^2)+_
    congr 1; apply Finset.sum_congr rfl; intro l _; ring
  unfold positionD momentumD
  rw [eq,he.fderiv]
  simp [L,V,a,momentumDirection,Pi.single_apply,mul_ite,ContinuousLinearMap.sum_apply,eq_comm]
  ring

/-- The squared Euclidean gradient of every measuring-plane storage has a
Gibbs integral at most a fixed explicit constant times the number of sites.
This is the gradient input to the desired storage variance inequality. -/
theorem physical_storage_gradient_mean {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hε1 : ε≤1) (j : Fin n) :
    let W := planeStorage (M:=M) ν g ε j
    let gradSq := fun x : Phase n M => ∑ i,((positionD i W x)^2+(momentumD i W x)^2)
    Integrable gradSq (gibbs n M ν g ε) ∧
    (∫ x,gradSq x ∂gibbs n M ν g ε) ≤
      (Fintype.card (Site n M):ℝ)*(1+(8*ν^4+384*g^2)/ν^2+120/(ν^2)^3) := by
  let W := planeStorage (M:=M) ν g ε j
  let F := fun x : Phase n M => ∑ i,((positionD i W x)^2+(momentumD i W x)^2)
  let G := gibbs n M ν g ε
  let q := fun (k : ℕ) (x : Phase n M) => ∑ i,x.1 i^k
  let m := fun x : Phase n M => ∑ i,x.2 i^2
  let C := 8*ν^4+384*g^2
  let N := (Fintype.card (Site n M):ℝ)
  have hC : 0≤C := by dsimp [C]; positivity
  have hW : ContDiff ℝ 1 W := by unfold W planeStorage layerPotential; fun_prop
  have hmD := hW.continuous_fderiv (by simp)
  have hmF : Measurable F := by
    apply Finset.measurable_sum; intro i _
    exact ((hmD.clm_apply continuous_const).measurable.pow_const 2).add ((hmD.clm_apply continuous_const).measurable.pow_const 2)
  have hp' (i : Site n M) : Integrable (fun x : Phase n M => x.2 i^2) G := by
    have h := gibbs_momentum_law hν hg hε i
    have mp : MeasurePreserving (fun x : Phase n M => x.2 i) G (gaussianReal 0 1) := ⟨(measurable_pi_apply i).comp measurable_snd,h.map_eq⟩
    exact ((memLp_id_gaussianReal' (μ:=0) (v:=1) 2 (by norm_num)).comp_measurePreserving mp).integrable_sq
  have hp : Integrable m G := integrable_finset_sum _ (fun i _ => hp' i)
  have hq (k) : Integrable (q k) G := integrable_finset_sum _ fun i _ => (gibbs_position_power_ibp hν hg hε i k).1
  let B := fun x => C*q 2 x+8*q 6 x+m x
  have hB : Integrable B G := (((hq 2).const_mul C).add ((hq 6).const_mul 8)).add hp
  have hb (x) : F x≤B x := by
    have hh := plane_position_gradient_bound ν g ε j x
    have hmom (i : Site n M) : (planeWeight j i.1*x.2 i)^2≤x.2 i^2 := by
      rw [mul_pow]; have h : planeWeight j i.1^2≤1 := by unfold planeWeight; split_ifs <;> norm_num
      exact mul_le_of_le_one_left (sq_nonneg _) h
    dsimp only [F,W,B]; simp_rw [Finset.sum_add_distrib,(planeStorage_partials ν g ε j x _).1,(planeStorage_partials ν g ε j x _).2]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hmom i)
    have he : ε^2≤1 := by nlinarith only [mul_le_mul hε1 hε1 hε zero_le_one]
    dsimp only [q,m,C]; nlinarith only [hh,h,mul_le_mul_of_nonneg_right he (show 0≤∑ i,x.1 i^6 by positivity)]
  have hF : Integrable F G := hB.mono' hmF.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (show 0≤F x by dsimp [F]; positivity)]; exact hb x)
  have h1 := gibbs_even_position_sum (n:=n) (M:=M) hν hg hε 1
  have h3 := gibbs_even_position_sum (n:=n) (M:=M) hν hg hε 3
  have ep1 : (∏ j ∈ Finset.range 1,((2*j:ℕ)+1:ℝ))=1 := by norm_num [Finset.prod_range_succ]
  have ep3 : (∏ j ∈ Finset.range 3,((2*j:ℕ)+1:ℝ))=15 := by norm_num [Finset.prod_range_succ]
  rw [ep1,one_mul,pow_one] at h1; rw [ep3] at h3
  change ν^2*(∫ x,q 2 x ∂G)≤N at h1
  change (ν^2)^3*(∫ x,q 6 x ∂G)≤15*N at h3
  have b1 : (∫ x,q 2 x ∂G)≤N/ν^2 := (le_div_iff₀ (sq_pos_of_pos hν)).mpr (by simpa only [mul_comm] using h1)
  have b3 : (∫ x,q 6 x ∂G)≤15*N/(ν^2)^3 := (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using h3)
  have hpm : (∫ x,m x ∂G)=N := by
    dsimp only [m]; rw [integral_finset_sum _ (fun i _ => hp' i)]
    simp only [G,gibbs_momentum_unit hν hg hε,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,N]
  refine ⟨hF,(integral_mono hF hB hb).trans ?_⟩
  change (∫ x,C*q 2 x+8*q 6 x+m x ∂G)≤N*(1+C/ν^2+120/(ν^2)^3)
  have i1 : Integrable (fun x => C*q 2 x) G := (hq 2).const_mul C
  have i2 : Integrable (fun x => 8*q 6 x) G := (hq 6).const_mul 8
  have i12 : Integrable (fun x => C*q 2 x+8*q 6 x) G := i1.add i2
  rw [integral_add i12 hp,integral_add i1 i2,
    integral_const_mul,integral_const_mul,hpm]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left b1 hC) (mul_le_mul_of_nonneg_left b3 (by norm_num : 0≤(8:ℝ)))) le_rfl).trans_eq
  ring


end
end SlabHeat3D
