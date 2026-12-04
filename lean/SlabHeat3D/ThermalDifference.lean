import SlabHeat3D.ThermalEnergyTail
import SlabHeat3D.TemperatureSource

namespace SlabHeat3D
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem sqrt_lip_one {x y : ℝ} (hx : 1≤x) (hy : 1≤y) :
    |Real.sqrt x-Real.sqrt y| ≤ |x-y| := by
  have hx' : 0≤x := by linarith
  have hy' : 0≤y := by linarith
  have hx1 : 1≤Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have he : x-y=(Real.sqrt x-Real.sqrt y)*(Real.sqrt x+Real.sqrt y) := by
    nlinarith only [Real.sq_sqrt hx',Real.sq_sqrt hy']
  rw [he,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg y])

private theorem unitFace_bound (b : Bool) (T : ℝ≥0) (z : PreparedSample n M)
    {u : ℝ} (hu : u ∈ Icc 0 (T:ℝ)) :
    ‖unitFace b z u-unitFace b z 0‖ ≤ ‖meshNoise (T+1) 1 z‖ := by
  let J := meshNoise (T+1) 1 z
  let t : Icc (0:ℝ) ((T+1:ℝ≥0):ℝ) := ⟨u,hu.1,by change u≤(T:ℝ)+1; linarith [hu.2]⟩
  rw [Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg J)).mpr ?_)
  · simpa [unitFace] using norm_nonneg J
  · intro i
    let k : Fin 1 × BathPort M := (0,b,i.2)
    have h := ((pi_norm_le_iff_of_nonneg (norm_nonneg (J t))).mp le_rfl k).trans (J.norm_coe_le_norm t)
    by_cases him : i.1 = (if b then Fin.last n else 0)
    · simpa [unitFace,him,J,meshNoise,k,t] using h
    · simpa [unitFace,him] using norm_nonneg J

private theorem drive_difference (T : ℝ≥0) (z : PreparedSample n M) {d e : ℝ}
    (hd : |d|≤1) (he : |e|≤1) {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) :
    ‖(actualDrive d z t-actualDrive d z 0)-(actualDrive e z t-actualDrive e z 0)‖ ≤
      |d-e| *(2*‖meshNoise (T+1) 1 z‖) := by
  have h₁ := abs_le.mp hd
  have h₂ := abs_le.mp he
  let l := unitFace false z t-unitFace false z 0
  let r := unitFace true z t-unitFace true z 0
  let R := ‖meshNoise (T+1) 1 z‖
  have hL : |Real.sqrt (2+d)-Real.sqrt (2+e)|≤|d-e| := by
    simpa [add_sub_add_left_eq_sub] using sqrt_lip_one (x:=2+d) (y:=2+e) (by linarith [h₁.1]) (by linarith [h₂.1])
  have hR : |Real.sqrt (2-d)-Real.sqrt (2-e)|≤|d-e| := by
    simpa only [show (2-d)-(2-e)= -(d-e) by ring,abs_neg] using sqrt_lip_one (x:=2-d) (y:=2-e) (by linarith [h₁.2]) (by linarith [h₂.2])
  have eq (a : ℝ) : actualDrive a z t-actualDrive a z 0 = Real.sqrt (2+a) • l + Real.sqrt (2-a) • r := by
    rw [actualDrive_faces,actualDrive_faces]; dsimp only [l,r]; rw [smul_sub,smul_sub]; abel
  rw [eq,eq,show ∀ (a b c d : ℝ), (a • l+b • r)-(c • l+d • r)=(a-c) • l+(b-d) • r by
    intros; rw [sub_smul,sub_smul]; abel]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul]
  have hl := mul_le_mul hL (unitFace_bound false T z ht) (norm_nonneg l) (abs_nonneg (d-e))
  have hr := mul_le_mul hR (unitFace_bound true T z ht) (norm_nonneg r) (abs_nonneg (d-e))
  change _*‖l‖+_*‖r‖ ≤ |d-e| *(2*R)
  dsimp only [l,r,R]; simp only [Real.norm_eq_abs]; linarith only [hl,hr]

/-- Uniform in time two-bias phase estimate, using only the energies of the two
true paths. The stochastic part is an unscaled, directly observed bath norm. -/
theorem physical_phase_temperature_difference {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) (z : PreparedSample n M) {U d e : ℝ} (hU : 0≤U) (hd : |d|≤1) (he : |e|≤1)
    (hx : ∀ t ∈ Icc 0 (T:ℝ), Real.sqrt (energy ν g ε (microPath ν g ε d z t))≤U)
    (hy : ∀ t ∈ Icc 0 (T:ℝ), Real.sqrt (energy ν g ε (microPath ν g ε e z t))≤U)
    {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) :
    dist (microPath ν g ε d z t) (microPath ν g ε e z t) ≤
      |d-e| *(2*‖meshNoise (T+1) 1 z‖)*Real.exp ((1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*U)*(T:ℝ)) := by
  let K : ℝ≥0 := ⟨1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*U,by positivity⟩
  have hK : 0<(K:ℝ) := by change 0<1+_+6*Real.sqrt ε*U; positivity
  have hs := record_stability_on_paths hK (smooth_slabDrift ν g ε).continuous (actualDrive_continuous d z)
    (actualDrive_continuous e z) (preparedState_record hν hg hε d T z) (preparedState_record hν hg hε e T z)
    (fun s h => drive_difference T z hd he h) (fun s h =>
      (slabDrift_secant_le ν hg hε hU _ _ (hx s h) (hy s h)).trans
        (mul_le_mul_of_nonneg_right (by change _≤1+_+_; linarith) dist_nonneg)) ht
  rw [dist_self,zero_add] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le)) (by positivity))

private theorem momentum_energy_bound (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε)
    (x : Phase n M) (i : Site n M) : |x.2 i|≤2*Real.sqrt (energy ν g ε x) := by
  have hc := energy_coercive ν hg hε x
  have hi := Finset.single_le_sum (s:=Finset.univ) (fun (j : Site n M) _ => show 0≤x.2 j^2/2 by positivity) (Finset.mem_univ i)
  have hp : 0≤∑ j,ν^2*x.1 j^2/2 := by positivity
  have h0 : 0≤energy ν g ε x := by nlinarith only [hc,hi,hp,sq_nonneg (x.2 i)]
  have he := Real.le_sqrt_of_sq_le (show |x.2 i|^2 ≤ 4*energy ν g ε x by rw [sq_abs]; nlinarith only [hc,hi,hp,h0])
  rwa [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]] at he

private theorem sigma_difference (ν : ℝ) {g ε U : ℝ} (hg : 0≤g) (hε : 0≤ε) (hU : 0≤U)
    (x y : Phase n M) (hx : Real.sqrt (energy ν g ε x)≤U) (hy : Real.sqrt (energy ν g ε y)≤U) :
    |sigma x.2-sigma y.2|≤4*area M*U*dist x y := by
  let f (i : Site n M) := x.2 i^2-y.2 i^2
  let C := 4*U*dist x y
  have h (i : Site n M) : ‖f i‖≤C := by
    have h1 : ‖x.2 i-y.2 i‖≤dist x y :=
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (x.2-y.2))).mp le_rfl i).trans
        (by rw [dist_eq_norm,Prod.norm_def]; exact le_max_right ..)
    have h2 : |x.2 i+y.2 i|≤4*U := by
      apply (abs_add_le ..).trans
      linarith only [momentum_energy_bound ν hg hε x i,momentum_energy_bound ν hg hε y i,hx,hy]
    change |x.2 i^2-y.2 i^2| ≤ _
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  have face (j : Face M → Site n M) : ‖∑ a,f (j a)‖≤area M*C :=
    (norm_sum_le ..).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h (j i))).trans_eq
      (by simp [area,nsmul_eq_mul,pow_two]))
  have eq : sigma x.2-sigma y.2=((∑ a,f (left a))-(∑ a,f (right a)))/2 := by
    simp [sigma,f,Finset.sum_sub_distrib]; ring
  rw [eq,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
  have hh := (norm_sub_le (∑ a,f (left a)) (∑ a,f (right a))).trans (add_le_add (face left) (face right))
  change |_-_|≤area M*C+area M*C at hh
  dsimp only [C] at hh
  linarith only [hh]

/-- An integrable random Lipschitz constant for the original polynomial source,
uniform in time and all pairs of biases in [-1,1]. -/
theorem physical_sigma_temperature_lipschitz {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) :
    ∃ B : PreparedSample n M → ℝ, Integrable B (preparedLaw n M ν g ε) ∧ (∀ z, 0≤B z) ∧
      ∀ z (d e : ℝ), |d|≤1 → |e|≤1 → ∀ t ∈ Icc 0 (T:ℝ),
        |sigma (microPath ν g ε d z t).2-sigma (microPath ν g ε e z t).2| ≤ B z*|d-e| := by
  let A := 1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖
  let a := 6*Real.sqrt ε*(T:ℝ)
  have ha : 0≤a := by dsimp [a]; positivity
  let p := 2*(a+1)
  have hp : 0<p := by dsimp [p]; positivity
  obtain ⟨U,hUm,hU,hI,hH⟩ := physical_sqrt_energy_exponential (n:=n) (M:=M) hν hg hε T hp
  let V := fun z : PreparedSample n M => ‖meshNoise (T+1) 1 z‖
  let C := 8*area M*Real.exp (A*(T:ℝ))
  let B := fun z => C*((V z)^2 + Real.exp (p*U z))
  let h : ℝ≥0 := T+1
  have hh : 0<h := by dsimp [h]; positivity
  let b := 1/(4*(h:ℝ))
  have hb : 0<b := by dsimp [b]; positivity
  have hb' : b<1/(2*(h:ℝ)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact mul_lt_mul_of_pos_right (by norm_num) hh
  have hI' := meshNoise_exp_square_integrable (n:=n) (M:=M) hν hg hε hh 1 hb hb'
  have hV : Integrable (fun z => (V z)^2) (preparedLaw n M ν g ε) := by
    refine (hI'.div_const b).mono' (((meshNoise_measurable (n:=n) (M:=M) h 1).norm.pow_const 2).aestronglyMeasurable) (ae_of_all _ (fun z => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply (le_div_iff₀ hb).mpr
    change V z^2*b≤Real.exp (b*V z^2)
    linarith only [Real.add_one_le_exp (b*V z^2)]
  have harea : 0≤area M := by unfold area; positivity
  have hC : 0≤C := by dsimp only [C]; positivity
  refine ⟨B,(hV.add hI).const_mul C,fun z => by dsimp only [B]; positivity,?_⟩
  intro z d e hd he t ht
  have hHd := hH z d (hd.trans (by norm_num : (1:ℝ)≤2))
  have hHe := hH z e (he.trans (by norm_num : (1:ℝ)≤2))
  have hdif := physical_phase_temperature_difference hν hg hε T z (hU z) hd he hHd hHe ht
  have hu0 := hU z
  have hs := sigma_difference ν hg hε (hU z) _ _ (hHd t ht) (hHe t ht)
  apply hs.trans ((mul_le_mul_of_nonneg_left hdif (by positivity : 0≤4*area M*U z)).trans ?_)
  have hex : Real.exp ((1+‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*U z)*(T:ℝ)) =
      Real.exp (A*(T:ℝ))*Real.exp (a*U z) := by rw [←Real.exp_add]; congr 1; dsimp [A,a]; ring
  rw [hex]
  have hu : U z*Real.exp (a*U z) ≤ Real.exp ((a+1)*U z) := by
    rw [add_mul,one_mul,Real.exp_add,mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (U z)]
  let W := Real.exp ((a+1)*U z)
  have hsq : W^2=Real.exp (p*U z) := by dsimp [W,p]; rw [sq,←Real.exp_add]; congr 1; ring
  have hVW : V z*W≤V z^2+Real.exp (p*U z) := by rw [←hsq]; nlinarith only [sq_nonneg (V z-W),sq_nonneg (V z),sq_nonneg W]
  calc
    _ = (C*|d-e|)*(V z*(U z*Real.exp (a*U z))) := by dsimp [C,V]; ring
    _ ≤ (C*|d-e|)*(V z*W) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) (by positivity)
    _ ≤ (C*|d-e|)*(V z^2+Real.exp (p*U z)) := mul_le_mul_of_nonneg_left hVW (by positivity)
    _ = _ := by dsimp [B]; ring

end
end SlabHeat3D
