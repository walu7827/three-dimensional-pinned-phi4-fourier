import SlabHeat3D.PropagatedDrift

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

/-- An L² envelope for every normalized genuine drift displacement on the
unit window. Endpoints of the physical bias range are included. -/
theorem window_displacement_L2 :
    ∃ B : PreparedSample n M → ℝ, MemLp B 2 (preparedLaw n M ν g ε) ∧ (∀ z,0≤B z) ∧
    ∀ z (d : ℝ), |d|≤2 → ∀ t ∈ Icc (0:ℝ) 1, dist (microPath ν g ε d z t) (bathOnlyState d z t) ≤ B z*t := by
  obtain ⟨B,hB,h0,h⟩ := physical_drift_L2_envelope (n:=n) (M:=M) hν hg hε 1
  refine ⟨B,hB,h0,?_⟩
  intro z d hd t ht
  let X := microPath ν g ε d z
  let D := ∫ u in (0:ℝ)..t,slabDrift ν g ε (X u)
  have hx := (preparedState_record hν hg hε d 1 z).2 t ht
  have he : X t-bathOnlyState d z t=D := by
    change X t = z.1+D+_ at hx
    rw [hx]; dsimp only [bathOnlyState]; abel
  rw [dist_eq_norm]; change ‖X t-bathOnlyState d z t‖≤_; rw [he]
  have h' := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=t)
    (f:=fun r => slabDrift ν g ε (X r)) (C:=B z) (fun r hr => by
      rw [uIoc_of_le ht.1] at hr; exact h z d hd r ⟨hr.1.le,hr.2.trans ht.2⟩)
  simpa only [sub_zero,abs_of_nonneg ht.1] using h'

omit hν in
/-- The energy of the pure additive update uses the original position energy
and the supremum of the genuine face increments on [0,1]. -/
theorem bathOnly_energy_mesh_bound (z : PreparedSample n M) {d t : ℝ} (hd : |d|≤2) (ht : t ∈ Icc (0:ℝ) 1) :
    energy ν g ε (bathOnlyState d z t) ≤ 2*energy ν g ε z.1+
      (Fintype.card (Site n M):ℝ)*(4*‖meshNoise 1 1 z‖)^2 := by
  let r := ‖meshNoise 1 1 z‖
  let v : Icc (0:ℝ) ((1:ℝ≥0):ℝ) := ⟨t,ht⟩
  have hw (b : Bool) (i : Face M) : |faceRecord z.2 b t i-faceRecord z.2 b 0 i|≤r := by
    let p : Fin 1 × BathPort M := (0,b,i)
    have h := ((pi_norm_le_iff_of_nonneg (norm_nonneg (meshNoise 1 1 z v))).mp le_rfl p).trans
      ((meshNoise 1 1 z).norm_coe_le_norm v)
    simpa [meshNoise,v,p,r] using h
  have he := energy_momentum_add_le ν hg hε z.1.1 z.1.2 (cellDrive d z 0 t) (h:=1) (by norm_num)
  have heq : bathOnlyState d z t=(z.1.1,z.1.2+cellDrive d z 0 t) := by
    apply Prod.ext
    · change z.1.1+(0-0)=z.1.1; simp
    · rfl
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Site n M) _ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (cell_bath_bound (norm_nonneg _) hd z hw i) 2) (by norm_num : 0≤(2:ℝ)))
  simp only [sq_abs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  rw [heq]; apply he.trans
  norm_num only [div_one,one_add_one_eq_two]; change _ ≤ 2*energy ν g ε z.1+_* (4*r)^2
  nlinarith only [hs]

/-- One common exponentially integrable energy bound for both the actual and
the pure-bath short-window endpoints, at every physical bias. -/
theorem short_window_energy {p : ℝ} (hp : 0<p) :
    ∃ V : PreparedSample n M → ℝ, Measurable V ∧ (∀ z,0≤V z) ∧
      Integrable (fun z => Real.exp (p*V z)) (preparedLaw n M ν g ε) ∧
      ∀ z (d : ℝ), |d|≤2 → ∀ t ∈ Icc (0:ℝ) 1,
        Real.sqrt (energy ν g ε (microPath ν g ε d z t))≤V z ∧
        Real.sqrt (energy ν g ε (bathOnlyState d z t))≤V z := by
  obtain ⟨U,hm,hU,hi,hh⟩ := physical_sqrt_energy_exponential (n:=n) (M:=M) hν hg hε 1 (p:=4*p) (by positivity)
  let m := (Fintype.card (Site n M):ℝ)
  let c := 4*(m+1)
  let r := fun z : PreparedSample n M => ‖meshNoise 1 1 z‖
  let V := fun z => 2*U z+c*r z
  have hm0 : 0≤m := Nat.cast_nonneg _
  have hc : 0≤c := by dsimp [c]; positivity
  have hr : Measurable r := (meshNoise_measurable 1 1).norm
  have hV : Measurable V := (hm.const_mul 2).add (hr.const_mul c)
  have hj := meshNoise_exp_square_integrable (n:=n) (M:=M) hν hg hε (h:=1) (by norm_num) 1 (b:=1/4) (by norm_num) (by norm_num)
  let a := 2*p*c
  have hj' : Integrable (fun z => Real.exp (a*r z)) (preparedLaw n M ν g ε) := by
    apply (hj.const_mul (Real.exp (a^2))).mono' (hr.const_mul a).exp.aestronglyMeasurable
    apply ae_of_all; intro z; rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_add]
    apply Real.exp_le_exp.mpr; change a*r z≤a^2+1/4*(r z)^2; nlinarith only [sq_nonneg (a-r z/2)]
  refine ⟨V,hV,fun z => by dsimp only [V]; positivity [hU z,norm_nonneg (meshNoise 1 1 z)],?_,?_⟩
  · apply (hi.add hj').mono' (hV.const_mul p).exp.aestronglyMeasurable
    apply ae_of_all; intro z
    change ‖Real.exp (p*(2*U z+c*r z))‖≤Real.exp (4*p*U z)+Real.exp (a*r z)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total (2*p*U z) (p*c*r z) with hb|hb
    · apply (Real.exp_le_exp.mpr (show p*(2*U z+c*r z)≤a*r z by dsimp only [a]; linarith only [hb])).trans
      linarith only [Real.exp_pos (4*p*U z)]
    · apply (Real.exp_le_exp.mpr (show p*(2*U z+c*r z)≤4*p*U z by linarith only [hb])).trans
      linarith only [Real.exp_pos (a*r z)]
  · intro z d hd t ht
    have hr0 : 0≤r z := norm_nonneg _
    have hV0 : 0≤V z := add_nonneg (by positivity [hU z]) (mul_nonneg hc hr0)
    constructor
    · exact (hh z d hd t ht).trans (by dsimp [V]; linarith only [hU z,mul_nonneg hc hr0])
    · apply (Real.sqrt_le_iff).mpr ⟨hV0,?_⟩
      have hi0 := hh z 0 (by norm_num) 0 (by simp)
      simp only [microPath,Real.toNNReal_zero,preparedState_zero hν hg hε] at hi0
      have h0 := (Real.sqrt_le_iff.mp hi0).2
      apply (bathOnly_energy_mesh_bound (ν:=ν) hg hε z hd ht).trans
      change 2*energy ν g ε z.1+m*(4*r z)^2≤(2*U z+c*r z)^2
      have hmc : m*16≤c^2 := by dsimp [c]; nlinarith only [sq_nonneg m,hm0]
      nlinarith only [h0,mul_le_mul_of_nonneg_right hmc (sq_nonneg (r z)),sq_nonneg (U z),mul_nonneg (mul_nonneg (hU z) hc) hr0]

end
end SlabHeat3D
