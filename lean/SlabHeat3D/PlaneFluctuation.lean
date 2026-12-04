import SlabHeat3D.PlaneHeatBalance
import SlabHeat3D.PhysicalHeatResponse

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private def weightedH (ν g ε : ℝ) (a : Fin (n+1) → ℝ) (x : Phase n M) :=
  (∑ i,a i.1*(x.2 i^2/2))+layerPotential ν g ε a x.1

private theorem weightedH_mono (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) (x : Phase n M)
    {a b : Fin (n+1) → ℝ} (h : ∀ k,a k≤b k) : weightedH ν g ε a x≤weightedH ν g ε b x := by
  unfold weightedH layerPotential
  apply add_le_add (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h _) (by positivity)))
  apply add_le_add (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h _) (by positivity)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun f _ =>
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num : (0:ℝ)≤2)) (sq_nonneg _))))
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h _) (by positivity))

private theorem weightedH_const (ν g ε c : ℝ) (x : Phase n M) : weightedH ν g ε (fun _ => c) x=c*energy ν g ε x := by
  unfold weightedH layerPotential energy hamiltonian potential
  dsimp only
  rw [show (c+c)/2=c by ring]
  simp_rw [←Finset.mul_sum]; ring

theorem planeStorage_energy_bound (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) (j : Fin n) (x : Phase n M) :
    |planeStorage ν g ε j x|≤energy ν g ε x/2 := by
  have hlo (k) : -(1/2:ℝ)≤planeWeight j k := by unfold planeWeight; split_ifs <;> norm_num
  have hhi (k) : planeWeight j k≤(1/2:ℝ) := by unfold planeWeight; split_ifs <;> norm_num
  have h1 := weightedH_mono ν hg hε x hlo
  have h2 := weightedH_mono ν hg hε x hhi
  rw [weightedH_const] at h1 h2
  change |weightedH ν g ε (planeWeight j) x|≤_
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

theorem planeStorage_continuous (ν g ε : ℝ) (j : Fin n) : Continuous (planeStorage (M:=M) ν g ε j) := by
  unfold planeStorage layerPotential; fun_prop

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

theorem planeStorage_gibbs_L2 (j : Fin n) : MemLp (planeStorage ν g ε j) 2 G := by
  have hm := (planeStorage_continuous (M:=M) ν g ε j).measurable
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hI := gibbs_exp_energy_integrable (n:=n) (M:=M) hν hg hε (θ:=1/2) (by norm_num)
  apply (hI.const_mul 4).mono' (hm.pow_const 2).aestronglyMeasurable
  apply ae_of_all; intro x
  let H := energy ν g ε x
  have h1 := planeStorage_energy_bound ν hg hε j x
  have h2 : |planeStorage ν g ε j x|≤2*Real.exp (H/4) := by
    change _≤H/2 at h1; linarith only [h1,Real.add_one_le_exp (H/4)]
  rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans_eq
  change (2*Real.exp (H/4))^2=4*Real.exp ((1/2)*H)
  rw [mul_pow,←Real.exp_nat_mul]; push_cast; rw [show 2*(H/4)=(1/2)*H by ring]; ring

omit hν hg hε [NeZero M] in
private theorem norm_realization {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖=Real.sqrt (∫ z,f z^2 ∂μ) := by
  have hn : ‖hf.toLp f‖^2=∫ z,f z^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hz]
  rw [←hn,Real.sqrt_sq (norm_nonneg _)]

/-- Equilibrium plane-current fluctuations compared to the physical net
heat. The only spatial quantity left here is the variance of the true
storage at this plane, taken in the original Gibbs law. -/
theorem physical_plane_fluctuation_bound (j : Fin n) {T : ℝ≥0} (hT : 0<T) :
    let X := fun z : PreparedSample n M => microPath ν g ε 0 z
    let W := planeStorage (M:=M) ν g ε j
    let μW := ∫ x,W x ∂G
    let Q := fun z => recordQ ν g ε T (X z)
    let Y := fun z => planeHeat g j T (X z)
    MemLp Y 2 P ∧ |Real.sqrt (∫ z,Y z^2 ∂P)-Real.sqrt (∫ z,Q z^2 ∂P)|≤
      2*Real.sqrt (∫ x,(W x-μW)^2 ∂G) := by
  let W := planeStorage (M:=M) ν g ε j
  let S := fun x => W x-∫ y,W y ∂G
  let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
  let Y := fun z : PreparedSample n M => planeHeat g j T (microPath ν g ε 0 z)
  let Z := fun (t : ℝ≥0) (z : PreparedSample n M) => S (preparedState ν g ε 0 t z)
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have hn : 0<n := Nat.zero_lt_of_lt j.isLt
  have hQ : MemLp Q 2 P := (equilibrium_heat_fluctuation (M:=M) hν hg hε hn hT).1
  have hS : MemLp S 2 G := (planeStorage_gibbs_L2 (M:=M) hν hg hε j).sub (memLp_const _)
  have hZ (t) : MemLp (Z t) 2 P := hS.comp_measurePreserving (equilibrium_state_measurePreserving hν hg hε hn t)
  have eq (z) : Y z=Q z-(Z T z-Z 0 z) := by
    have e := physical_plane_storage_identity hν hg hε j T 0 z
    dsimp only at e
    change _-Y z=W (microPath ν g ε 0 z T)-W (microPath ν g ε 0 z 0) at e
    simp only [microPath,Real.toNNReal_coe,Real.toNNReal_zero] at e
    dsimp only [Q,Z,S,microPath,Real.toNNReal_coe,Real.toNNReal_zero]; linarith only [e]
  have hY : MemLp Y 2 P := (memLp_congr_ae (ae_of_all _ (fun z => (eq z).symm))).mp (hQ.sub ((hZ T).sub (hZ 0)))
  have en : hY.toLp Y=hQ.toLp Q-((hZ T).toLp (Z T)-(hZ 0).toLp (Z 0)) := by
    apply Lp.ext; filter_upwards [hY.coeFn_toLp,hQ.coeFn_toLp,(hZ T).coeFn_toLp,(hZ 0).coeFn_toLp,
      Lp.coeFn_sub ((hZ T).toLp (Z T)) ((hZ 0).toLp (Z 0)),
      Lp.coeFn_sub (hQ.toLp Q) ((hZ T).toLp (Z T)-(hZ 0).toLp (Z 0))] with z h1 h2 h3 h4 h5 h6
    simpa only [h1,h6,Pi.sub_apply,h2,h5,h3,h4] using eq z
  have he (t) : ‖(hZ t).toLp (Z t)‖=Real.sqrt (∫ x,S x^2 ∂G) := by
    rw [norm_realization]
    congr 1
    exact (preparedState_equilibrium_law (M:=M) hn hν hg hε t).integral_comp hS.integrable_sq.aestronglyMeasurable
  refine ⟨hY,?_⟩
  change |Real.sqrt (∫ z,Y z^2 ∂P)-Real.sqrt (∫ z,Q z^2 ∂P)|≤_
  rw [←norm_realization hY,←norm_realization hQ]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [en,sub_sub_cancel_left,norm_neg]
  calc
    _ ≤ _ := norm_sub_le ((hZ T).toLp (Z T)) ((hZ 0).toLp (Z 0))
    _ = _ := by rw [he,he]; ring


/-- All original fixed-window section and storage means exist. The finite
bias difference of plane and bath mean heats is exactly the difference of
storage means at the two endpoints, with no stationary preparation at d≠0. -/
theorem physical_plane_mean_balance (j : Fin n) (T : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    let X := fun z : PreparedSample n M => microPath ν g ε d z
    let W := planeStorage (M:=M) ν g ε j
    let Y := fun z => planeHeat g j T (X z)
    Integrable Y P ∧ meanPhysicalHeat n M ν g ε T d-(∫ z,Y z ∂P)=
      (∫ z,W (X z T) ∂P)-∫ x,W x ∂G := by
  let W := planeStorage (M:=M) ν g ε j
  let X := fun z : PreparedSample n M => microPath ν g ε d z
  let Q := fun z => recordQ ν g ε T (X z)
  let Y := fun z => planeHeat g j T (X z)
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  have hM := (planeStorage_continuous (M:=M) ν g ε j).measurable
  have hG := (planeStorage_gibbs_L2 (M:=M) hν hg hε j).integrable (by norm_num)
  have h0 : Integrable (fun z : PreparedSample n M => W z.1) P :=
    ((measurePreserving_fst (μ:=G) (ν:=bathLaw M)).integrable_comp hM.aestronglyMeasurable).mpr hG
  obtain ⟨U,_,hU,hi,h⟩ := physical_sqrt_energy_exponential (n:=n) (M:=M) hν hg hε T (p:=2) (by norm_num)
  have hT : Integrable (fun z => W (X z T)) P := by
    apply hi.mono' (hM.comp (microPath_measurable_at hν hg hε d T)).aestronglyMeasurable
    apply ae_of_all; intro z
    have he := (Real.sqrt_le_iff.mp (h z d hd T ⟨T.coe_nonneg,le_rfl⟩)).2
    have hb := planeStorage_energy_bound ν hg hε j (X z T)
    change |W (X z T)|≤Real.exp (2*U z)
    change |W (X z T)|≤energy ν g ε (X z T)/2 at hb
    change energy ν g ε (X z T)≤U z^2 at he
    apply (show |W (X z T)|≤U z^2 by linarith only [hb,he,sq_nonneg (U z)]).trans
    rw [two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (hU z) (by linarith only [Real.add_one_le_exp (U z)]) 2
  have htemps := abs_le.mp hd
  have hQ : Integrable Q P := (biased_physical_heat_mean (M:=M) hν hg hε (Nat.zero_lt_of_lt j.isLt) d (by linarith [htemps.1]) (by linarith [htemps.2]) T).1
  have hE (z) : Y z=Q z-(W (X z T)-W z.1) := by
    have e := physical_plane_storage_identity hν hg hε j T d z
    change Q z-Y z=W (X z T)-W (microPath ν g ε d z 0) at e
    simp only [microPath,Real.toNNReal_zero,preparedState_zero hν hg hε] at e; linarith only [e]
  have hD : Integrable (fun z => W (X z T)-W z.1) P := hT.sub h0
  have hY : Integrable Y P := (hQ.sub hD).congr (ae_of_all _ fun z => (hE z).symm)
  refine ⟨hY,?_⟩
  have hi0 : (∫ z : PreparedSample n M,W z.1 ∂P)=∫ x,W x ∂G := by
    change (∫ z,W z.1 ∂(G).prod (bathLaw M))=_
    rw [integral_prod _ h0]; simp
  change (∫ z,Q z ∂P)-(∫ z,Y z ∂P)=(∫ z,W (X z T) ∂P)-∫ x,W x ∂G
  simp_rw [hE]; rw [integral_sub hQ hD,integral_sub hT h0,hi0]; ring

/-- Fluctuation comparison in the paper's exact area-time normalization. -/
theorem normalized_plane_fluctuation (j : Fin n) {T : ℝ≥0} (hT : 0<T) :
    let X := fun z : PreparedSample n M => microPath ν g ε 0 z
    let W := planeStorage (M:=M) ν g ε j
    let μW := ∫ x,W x ∂G
    let Q := fun z => recordQ ν g ε T (X z)
    let Y := fun z => planeHeat g j T (X z)
    |Real.sqrt ((∫ z,Y z^2 ∂P)/(2*area M*(T:ℝ)))-Real.sqrt ((∫ z,Q z^2 ∂P)/(2*area M*(T:ℝ)))|≤
      2*Real.sqrt (∫ x,(W x-μW)^2 ∂G)/Real.sqrt (2*area M*(T:ℝ)) := by
  have h := (physical_plane_fluctuation_bound (M:=M) hν hg hε j hT).2
  dsimp only
  rw [Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _)),Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _)),
    ←sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)


end
end SlabHeat3D
