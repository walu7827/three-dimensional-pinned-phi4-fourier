import SlabHeat3D.StorageConvexity
import SlabHeat3D.WeakSource

namespace SlabHeat3D
open MeasureTheory Set
open scoped BigOperators Topology ENNReal ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε
local notation "H" => energy (n:=n) (M:=M) ν g ε
private abbrev boltz (ν g ε : ℝ) (x : Phase n M) := weight ν g ε x.1 x.2
local notation "ρ" => boltz (n:=n) (M:=M) ν g ε

omit hν in
private theorem energy_pos (x : Phase n M) : 0≤energy ν g ε x := by
  apply le_trans _ (energy_coercive ν hg hε x); positivity

private theorem coord_growth (i : Site n M) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : Phase n M, |x.1 i|≤C*(1+H x) := by
  refine ⟨1+1/ν^2,by positivity,?_⟩
  intro x
  have he := energy_coercive ν hg hε x
  have h1 := Finset.single_le_sum (s:=Finset.univ) (f:=fun j : Site n M => ν^2*x.1 j^2/2)
    (fun j _ => by positivity) (Finset.mem_univ i)
  have h2 : 0≤∑ j : Site n M,x.2 j^2/2 := by positivity
  have h3 : |x.1 i|≤1/2+H x/ν^2 := by
    have hb : |x.1 i|≤(ν^2/2+H x)/ν^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hν)).mpr
      have hsq : 0≤ν^2*((x.1 i)^2-2*|x.1 i|+1) := by
        rw [←sq_abs (x.1 i),show |x.1 i|^2-2*|x.1 i|+1=(|x.1 i|-1)^2 by ring]; positivity
      nlinarith only [he,h1,h2,hsq]
    apply hb.trans_eq; field_simp
  apply h3.trans; simp only [div_eq_mul_inv,one_mul]; nlinarith only [energy_pos (ν:=ν) hg hε x,inv_nonneg.mpr (sq_nonneg ν)]

omit hν in
private theorem force_growth (i : Site n M) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : Phase n M, |positionD i H x|≤C*(1+H x) := by
  let e : Field n M := Pi.single i 1
  let J := |potential ν g ε e|+|potential ν g ε (-e)|
  have hJ : 0≤J := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨4*(1+J),by positivity,?_⟩; intro x
  have hV : potential ν g ε x.1≤H x := by
    change _≤(∑ j,x.2 j^2/2)+_; linarith only [show 0≤∑ j : Site n M,x.2 j^2/2 by positivity]
  have h1 := potential_work_le ν hg hε x.1 e
  have h2 := potential_work_le ν hg hε x.1 (-e); rw [map_neg] at h2
  have b : potential ν g ε e≤J := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have c : potential ν g ε (-e)≤J := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  rw [show positionD i H x=fderiv ℝ (potential ν g ε) x.1 e from position_energy_direction ν g ε x.1 x.2 e]
  exact abs_le.mpr ⟨by nlinarith only [hV,h2,c,mul_nonneg hJ (energy_pos (ν:=ν) hg hε x)],by nlinarith only [hV,h1,b,mul_nonneg hJ (energy_pos (ν:=ν) hg hε x)]⟩

/-- An observable of polynomial energy growth is integrable against the
actual interacting Boltzmann weight, with no compact-support requirement. -/
theorem weighted_poly_integrable {f : Phase n M → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0≤C) (k : ℕ)
    (h : ∀ x,|f x|≤C*(1+H x)^k) : Integrable (fun x => ρ x*f x) := by
  let K := 2*((k:ℝ)+1)
  have hK : 0<K := by dsimp [K]; positivity
  have hK1 : 1≤K := by dsimp [K]; linarith only [Nat.cast_nonneg k (α:=ℝ)]
  have hi := boltzmann_integrable (n:=n) (M:=M) hν hg hε (β:=1/2) (by norm_num)
  apply (hi.const_mul (C*K^k)).mono' ((weight_continuous ν g ε).measurable.mul hf).aestronglyMeasurable
  apply ae_of_all; intro x
  let E := H x
  have hE : 0≤E := energy_pos hg hε x
  have hb : 1+E≤K*Real.exp (E/K) := by
    have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (E/K)) hK.le
    have he : K*(E/K+1)=E+K := by field_simp
    linarith only [b,he,hK1]
  have hp := (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤1+E) hb k) hC)
  have hρ : ρ x=Real.exp (-E) := rfl
  change |ρ x*f x|≤(C*K^k)*Real.exp (-(1/2)*E)
  rw [abs_mul,hρ,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans
  rw [mul_pow,←Real.exp_nat_mul]
  change Real.exp (-E)*(C*(K^k*Real.exp ((k:ℝ)*(E/K))))≤(C*K^k)*Real.exp (-(1/2)*E)
  rw [show Real.exp (-E)*(C*(K^k*Real.exp ((k:ℝ)*(E/K))))=C*K^k*(Real.exp (-E)*Real.exp ((k:ℝ)*(E/K))) by ring,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hel : (k:ℝ)*(E/K)≤E/2 := by
    rw [←mul_div_assoc,div_le_iff₀ hK]; dsimp only [K]; nlinarith only [hE]
  linarith

private theorem w_integrable_iff {f : Phase n M → ℝ} :
    Integrable f G ↔ Integrable (fun x => ρ x*f x) := by
  let Z := partition n M ν g ε
  have hz : 0<Z := partition_pos hν hg hε
  have hc := (weight_continuous (n:=n) (M:=M) ν g ε).div_const Z
  rw [gibbs,integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have eq : (fun x : Phase n M => (ENNReal.ofReal (ρ x/Z)).toReal • f x)=fun x => (ρ x*f x)/Z := by
    funext x; rw [ENNReal.toReal_ofReal (div_nonneg (show 0≤ρ x from (Real.exp_pos _).le) hz.le),smul_eq_mul]; ring
  rw [eq]; constructor
  · intro h; simpa only [div_mul_cancel₀ _ hz.ne'] using h.mul_const Z
  · intro h; exact h.div_const Z

/-- Original Gibbs integration by parts, in any position coordinate, for
every nonnegative integer power. Both the polynomial test and its
force product are explicitly integrable. -/
theorem gibbs_position_power_ibp (i : Site n M) (k : ℕ) :
    Integrable (fun x : Phase n M => x.1 i^k) G ∧
    Integrable (fun x : Phase n M => x.1 i^(k+1)*positionD i H x) G ∧
    (∫ x : Phase n M,x.1 i^(k+1)*positionD i H x ∂G)=
      ((k:ℝ)+1)*∫ x : Phase n M,x.1 i^k ∂G := by
  let P := fun (k : ℕ) (x : Phase n M) => x.1 i^k
  let D := fun x => positionD i H x
  let v : Phase n M := (Pi.single i 1,0)
  have hP (a) : ContDiff ℝ ∞ (P a) := by unfold P; fun_prop
  have hD : Measurable D := (((smooth_energy ν g ε).fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const).measurable
  obtain ⟨A,hA,ha⟩ := coord_growth hν hg hε i
  obtain ⟨B,hB,hb⟩ := force_growth (ν:=ν) hg hε i
  have hp a x : |P a x|≤A^a*(1+H x)^a := by
    change |x.1 i^a|≤_; rw [abs_pow,←mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ha x) a
  have hi (a) := weighted_poly_integrable hν hg hε (hP a).continuous.measurable (pow_nonneg hA a) a (hp a)
  have hj : Integrable (fun x : Phase n M => ρ x*(P (k+1) x*D x)) := by
    apply weighted_poly_integrable hν hg hε ((hP _).continuous.measurable.mul hD) (mul_nonneg (pow_nonneg hA (k+1)) hB) (k+1+1)
    intro x; rw [abs_mul,pow_succ (1+H x) (k+1)]
    apply (mul_le_mul (hp (k+1) x) (hb x) (abs_nonneg _) (mul_nonneg (pow_nonneg hA (k+1)) (pow_nonneg (by linarith only [energy_pos (ν:=ν) hg hε x]) _))).trans_eq; ring
  refine ⟨(w_integrable_iff hν hg hε).mpr (hi k),(w_integrable_iff hν hg hε).mpr hj,?_⟩
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI : (volume : Measure (Phase n M)).IsAddHaarMeasure := by change ((volume : Measure (Field n M)).prod volume).IsAddHaarMeasure; infer_instance
  have hw : Differentiable ℝ ρ := (smooth_energy ν g ε).differentiable (by simp) |>.neg.exp
  have dw (x) : fderiv ℝ ρ x v= -(ρ x*D x) := by
    change fderiv ℝ (fun x => Real.exp (-H x)) x v=_
    have he := (smooth_energy (n:=n) (M:=M) ν g ε).differentiable (by simp) x
    rw [fderiv_exp (f:=fun y : Phase n M => -H y) he.neg,show fderiv ℝ (fun y => -H y) x= -fderiv ℝ H x from he.hasFDerivAt.neg.fderiv]
    simp [D,v,positionD,boltz,weight,energy]
  have dp (x) : fderiv ℝ (P (k+1)) x v=((k:ℝ)+1)*P k x := by
    let L : Phase n M →L[ℝ] ℝ := (ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.fst ℝ (Field n M) (Field n M))
    have he : P (k+1)=fun x => (L x)^(k+1) := rfl
    rw [he,(L.hasFDerivAt.pow (k+1)).fderiv]; simp [L,v,P]
  have h1 : Integrable (fun x => fderiv ℝ ρ x v * P (k+1) x) := by
    apply hj.neg.congr; apply ae_of_all; intro x; change -(ρ x*(P (k+1) x*D x))=fderiv ℝ ρ x v*P (k+1) x; rw [dw]; ring
  have h2 : Integrable (fun x => ρ x*fderiv ℝ (P (k+1)) x v) := by
    apply ((hi k).const_mul ((k:ℝ)+1)).congr; apply ae_of_all; intro x; change ((k:ℝ)+1)*(ρ x*P k x)=ρ x*fderiv ℝ (P (k+1)) x v; rw [dp]; ring
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 (hi (k+1)) (fun x _ => hw x) (fun x _ => (hP _).differentiable (by simp) x)
  simp_rw [dp,dw,show ∀ x : Phase n M,-(ρ x*D x)*P (k+1) x= -(ρ x*(P (k+1) x*D x)) by intro; ring,
    show ∀ x : Phase n M,ρ x*(((k:ℝ)+1)*P k x)=((k:ℝ)+1)*(ρ x*P k x) by intro; ring] at eq
  rw [integral_const_mul,integral_neg,neg_neg] at eq
  rw [gibbs_integral_eq hν hg hε,gibbs_integral_eq hν hg hε]
  change (∫ x,ρ x*(P (k+1) x*D x))/_=_
  rw [←eq]; ring

end
end SlabHeat3D
