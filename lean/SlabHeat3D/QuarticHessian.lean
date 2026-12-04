import SlabHeat3D.PotentialWork
/-! The original quartic Hessian scale in the finite-time variation estimate. -/
namespace SlabHeat3D
open Set MeasureTheory
open scoped ContDiff BigOperators NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]
private abbrev ev (i : Site n M) : Field n M →L[ℝ] ℝ := ContinuousLinearMap.proj i
private def bond (i j : Site n M) : Field n M →L[ℝ] ℝ := ev i - ev j
private def term (w : Field n M) (i j : Site n M) : Field n M →L[ℝ] ℝ :=
  (bond i j w) • bond i j

private def harmonicGrad (ν g : ℝ) (w : Field n M) : Field n M →L[ℝ] ℝ :=
  (∑ i, (ν^2*w i) • ev i) + g •
    ((∑ j : Fin n, ∑ a : Face M, term w (j.succ,a) (j.castSucc,a)) +
      ∑ s : Site n M, (term w (s.1,shiftY s.2) s + term w (s.1,shiftZ s.2) s))

private theorem pot_direction (ν g ε : ℝ) (q w : Field n M) :
    fderiv ℝ (potential ν g ε) q w = harmonicGrad ν g w q + ∑ i, ε*(q i)^3*w i := by
  let γ := fun t : ℝ => q+t • w
  have hd : HasDerivAt γ w 0 := by simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add q)
  have hs (i : Site n M) : HasDerivAt (fun t => γ t i) (w i) 0 := (ev i).hasFDerivAt.comp_hasDerivAt 0 hd
  have hsite (i : Site n M) : HasDerivAt (fun t => ν^2*(γ t i)^2/2+ε*(γ t i)^4/4)
      (ν^2*w i*q i+ε*(q i)^3*w i) 0 := by
    convert ((((hs i).pow 2).const_mul (ν^2)).div_const 2).add ((((hs i).pow 4).const_mul ε).div_const 4) using 1
    simp [γ]; ring
  have he (i j : Site n M) : HasDerivAt (fun t => (γ t i-γ t j)^2) (2*(term w i j q)) 0 := by
    convert ((hs i).sub (hs j)).pow 2 using 1
    simp [γ,term,bond,ev]; ring
  have hn (j : Fin n) := HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => he (j.succ,a) (j.castSucc,a))
  have ht := HasDerivAt.fun_sum (u:=Finset.univ) (fun s _ => (he (s.1,shiftY s.2) s).add (he (s.1,shiftZ s.2) s))
  have hv := (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hsite i)).add
    (((HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hn j)).add ht).const_mul (g/2))
  have hc : ContDiff ℝ 1 (potential (n:=n) (M:=M) ν g ε) := by unfold potential; fun_prop
  have hh := ((hc.differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have eq := hh.unique hv
  simp only [γ,zero_smul,add_zero] at eq
  rw [eq]
  simp only [harmonicGrad,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ev,ContinuousLinearMap.proj_apply,Finset.sum_add_distrib]
  simp_rw [←Finset.mul_sum]
  ring

/-- The continuous linear drift of the slab with the on-site quartic coefficient set to zero. -/
def harmonicSlabDrift (ν g : ℝ) : Phase n M →L[ℝ] Phase n M :=
  let P₁ := ContinuousLinearMap.fst ℝ (Field n M) (Field n M)
  let P₂ := ContinuousLinearMap.snd ℝ (Field n M) (Field n M)
  P₂.prod (ContinuousLinearMap.pi (fun i => -((harmonicGrad ν g (Pi.single i 1)).comp P₁) - (friction i) • ((ev i).comp P₂)))

theorem physical_drift_split (ν g ε : ℝ) (x : Phase n M) :
    slabDrift ν g ε x = harmonicSlabDrift ν g x - (0,fun i => ε*(x.1 i)^3) := by
  apply Prod.ext
  · simp [slabDrift,harmonicSlabDrift]
  · ext i
    change -positionD i (energy ν g ε) x - friction i*x.2 i =
      -(harmonicGrad ν g (Pi.single i 1) x.1)-friction i*x.2 i-ε*(x.1 i)^3
    rw [positionD,position_energy_direction,pot_direction]
    classical
    simp [Pi.single_apply,sub_eq_add_neg]; ring

/-- Directional linearization of the original forced slab drift. Only the on-site
quartic pinning contributes a state-dependent coefficient. -/
theorem slabDrift_tangent (ν g ε : ℝ) (x v : Phase n M) :
    fderiv ℝ (slabDrift ν g ε) x v =
      harmonicSlabDrift ν g v - (0,fun i => 3*ε*(x.1 i)^2*v.1 i) := by
  let γ := fun t : ℝ => x+t • v
  have hd : HasDerivAt γ v 0 := by simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hx (i : Site n M) : HasDerivAt (fun t => (γ t).1 i) (v.1 i) 0 :=
    ((ev i).comp (ContinuousLinearMap.fst ℝ (Field n M) (Field n M))).hasFDerivAt.comp_hasDerivAt 0 hd
  have hc (i : Site n M) : HasDerivAt (fun t => ε*((γ t).1 i)^3) (3*ε*(x.1 i)^2*v.1 i) 0 := by
    convert ((hx i).pow 3).const_mul ε using 1; simp only [γ,zero_smul,add_zero]; ring
  have hn := (hasDerivAt_pi.mpr hc)
  have hh := ((harmonicSlabDrift ν g).hasFDerivAt.comp_hasDerivAt 0 hd).sub ((hasDerivAt_const (0:ℝ) (0:Field n M)).prodMk hn)
  have hD := ((smooth_slabDrift (n:=n) (M:=M) ν g ε).differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have eq : slabDrift ν g ε ∘ γ = (harmonicSlabDrift ν g) ∘ γ - (fun t => ((0,fun i => ε*((γ t).1 i)^3) : Phase n M)) :=
    funext (fun t => physical_drift_split ν g ε (γ t))
  rw [eq] at hD
  simpa [γ] using hD.unique hh

private theorem quartic_energy (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) (x : Phase n M) (i : Site n M) :
    ε*(x.1 i)^4 ≤ 4*energy ν g ε x := by
  have h := Finset.single_le_sum (f:=fun j => ε*(x.1 j)^4/4) (fun j _ => by positivity) (Finset.mem_univ i)
  have hb : 0 ≤ g/2 * ((∑ j : Fin n, ∑ a : Face M, (x.1 (j.succ,a)-x.1 (j.castSucc,a))^2) +
    ∑ s : Site n M, ((x.1 (s.1,shiftY s.2)-x.1 s)^2+(x.1 (s.1,shiftZ s.2)-x.1 s)^2)) := by positivity
  have hk : 0≤∑ j, x.2 j^2/2 := by positivity
  have hv : 0≤∑ j, ν^2*x.1 j^2/2 := by positivity
  unfold energy hamiltonian potential
  rw [Finset.sum_add_distrib]
  linarith only [h,hb,hk,hv]

private theorem quartic_stiffness (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) (x : Phase n M) (i : Site n M) :
    3*ε*(x.1 i)^2 ≤ 6*Real.sqrt ε*Real.sqrt (energy ν g ε x) := by
  have h := quartic_energy ν hg hε x i
  have b : (Real.sqrt ε*(x.1 i)^2)^2 ≤ 4*energy ν g ε x := by
    rwa [mul_pow,Real.sq_sqrt hε,←pow_mul]
  have e := Real.le_sqrt_of_sq_le b
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at e
  rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]] at e
  calc
    _ = (3*Real.sqrt ε)*(Real.sqrt ε*(x.1 i)^2) := by nlinarith [Real.sq_sqrt hε,congrArg (fun y => y*(x.1 i)^2) (Real.sq_sqrt hε)]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num : (0:ℝ)≤3) (Real.sqrt_nonneg ε))]

private theorem qcoord_le (x : Phase n M) (i : Site n M) : ‖x.1 i‖ ≤ ‖x‖ :=
  ((pi_norm_le_iff_of_nonneg (norm_nonneg x.1)).mp le_rfl i).trans (by rw [Prod.norm_def]; exact le_max_left ..)

/-- The quartic Hessian in response.tex controls the actual linearized drift at
the square-root energy scale, for the original free and periodic bonds. -/
theorem slabDrift_fderiv_le (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε) (x : Phase n M) :
    ‖fderiv ℝ (slabDrift ν g ε) x‖ ≤ ‖harmonicSlabDrift (n:=n) (M:=M) ν g‖ + 6*Real.sqrt ε*Real.sqrt (energy ν g ε x) := by
  let C := 6*Real.sqrt ε*Real.sqrt (energy ν g ε x)
  have hc : 0≤C := by dsimp [C]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) hc)
  intro v
  rw [slabDrift_tangent,add_mul]
  apply (norm_sub_le ..).trans (add_le_add ((harmonicSlabDrift ν g).le_opNorm v) ?_)
  rw [Prod.norm_def,norm_zero]
  exact max_le (mul_nonneg hc (norm_nonneg v)) ((pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg v))).mpr (fun i => by
    change ‖(3*ε*(x.1 i)^2)*v.1 i‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0≤3*ε*(x.1 i)^2)]
    exact mul_le_mul (quartic_stiffness ν hg hε x i) (qcoord_le v i) (norm_nonneg _) hc))

/-- The second state variation of the original drift is the mixed on-site quartic force term. -/
theorem slabDrift_second_tangent (ν g ε : ℝ) (x v w : Phase n M) :
    fderiv ℝ (fun y => fderiv ℝ (slabDrift ν g ε) y v) x w =
      -(0,fun i => 6*ε*x.1 i*w.1 i*v.1 i) := by
  let γ := fun t : ℝ => x+t • w
  have hd : HasDerivAt γ w 0 := by simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  have hx (i : Site n M) : HasDerivAt (fun t => (γ t).1 i) (w.1 i) 0 :=
    ((ev i).comp (ContinuousLinearMap.fst ℝ (Field n M) (Field n M))).hasFDerivAt.comp_hasDerivAt 0 hd
  have hc (i : Site n M) : HasDerivAt (fun t => 3*ε*((γ t).1 i)^2*v.1 i) (6*ε*x.1 i*w.1 i*v.1 i) 0 := by
    convert (((hx i).pow 2).const_mul (3*ε)).mul_const (v.1 i) using 1; simp only [γ,zero_smul,add_zero]; ring
  have hn := hasDerivAt_pi.mpr hc
  have hh := (hasDerivAt_const (0:ℝ) (harmonicSlabDrift ν g v)).sub ((hasDerivAt_const (0:ℝ) (0:Field n M)).prodMk hn)
  have hdiff : Differentiable ℝ (fun y => fderiv ℝ (slabDrift ν g ε) y v) := by
    have h := (smooth_slabDrift (n:=n) (M:=M) ν g ε).fderiv_right (m:=∞) (by simp)
    exact (h.clm_apply contDiff_const).differentiable (by simp)
  have hD := (hdiff (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have eq : (fun y => fderiv ℝ (slabDrift ν g ε) y v) ∘ γ =
      (fun _ => harmonicSlabDrift ν g v) - (fun t => ((0,fun i => 3*ε*((γ t).1 i)^2*v.1 i) : Phase n M)) :=
    funext (fun t => slabDrift_tangent ν g ε (γ t) v)
  rw [eq] at hD
  simpa [γ] using hD.unique hh

/-- Exact remainder of the original cubic force along a phase-space line. -/
theorem slabDrift_add_tangent (ν g ε a : ℝ) (x v : Phase n M) :
    slabDrift ν g ε (x+a • v) = slabDrift ν g ε x + a • (fderiv ℝ (slabDrift ν g ε) x v) +
      a^2 • ((0,fun i => -3*ε*x.1 i*(v.1 i)^2) : Phase n M) +
      a^3 • ((0,fun i => -ε*(v.1 i)^3) : Phase n M) := by
  rw [physical_drift_split,physical_drift_split,slabDrift_tangent,map_add,map_smul]
  apply Prod.ext
  · simp
  · ext i
    change ((harmonicSlabDrift ν g x).2 i+a*(harmonicSlabDrift ν g v).2 i)-ε*(x.1 i+a*v.1 i)^3 =
      ((harmonicSlabDrift ν g x).2 i-ε*(x.1 i)^3)+a*((harmonicSlabDrift ν g v).2 i-3*ε*(x.1 i)^2*v.1 i)+
        a^2*(-3*ε*x.1 i*(v.1 i)^2)+a^3*(-ε*(v.1 i)^3)
    ring

/-- A two-state bound on the true cubic force at the square-root energy scale.
It controls a finite temperature difference before taking its derivative. -/
theorem slabDrift_secant_le (ν : ℝ) {g ε U : ℝ} (hg : 0≤g) (hε : 0≤ε) (hU : 0≤U)
    (x y : Phase n M) (hx : Real.sqrt (energy ν g ε x) ≤ U)
    (hy : Real.sqrt (energy ν g ε y) ≤ U) :
    dist (slabDrift ν g ε x) (slabDrift ν g ε y) ≤
      (‖harmonicSlabDrift (n:=n) (M:=M) ν g‖+6*Real.sqrt ε*U)*dist x y := by
  let v := x-y
  let a := fun i : Site n M => ε*((x.1 i)^2+x.1 i*y.1 i+(y.1 i)^2)
  let K := 6*Real.sqrt ε*U
  have hK : 0≤K := by dsimp [K]; positivity
  have hst (q : Phase n M) (hq : Real.sqrt (energy ν g ε q)≤U) (i : Site n M) :
      3*ε*(q.1 i)^2≤K := (quartic_stiffness ν hg hε q i).trans
        (mul_le_mul_of_nonneg_left hq (by positivity))
  have ha (i) : |a i|≤K := by
    have h0 : 0≤(x.1 i)^2+x.1 i*y.1 i+(y.1 i)^2 := by
      nlinarith only [sq_nonneg (x.1 i+y.1 i),sq_nonneg (x.1 i),sq_nonneg (y.1 i)]
    rw [abs_of_nonneg (mul_nonneg hε h0)]
    nlinarith only [hst x hx i,hst y hy i,mul_nonneg hε (sq_nonneg (x.1 i-y.1 i))]
  have he : slabDrift ν g ε x-slabDrift ν g ε y =
      harmonicSlabDrift ν g v - ((0,fun i => a i*v.1 i) : Phase n M) := by
    rw [physical_drift_split,physical_drift_split]
    dsimp only [v]; rw [map_sub]
    apply Prod.ext
    · simp
    · ext i
      change (_-ε*(x.1 i)^3)-(_-ε*(y.1 i)^3) = (_-_)-a i*(x.1 i-y.1 i)
      dsimp [a]; ring
  rw [dist_eq_norm,dist_eq_norm,he,add_mul]
  apply (norm_sub_le ..).trans (add_le_add ((harmonicSlabDrift ν g).le_opNorm v) ?_)
  rw [Prod.norm_def,norm_zero]
  apply max_le (mul_nonneg hK (norm_nonneg v))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg v))).mpr
  intro i
  change ‖a i*v.1 i‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (ha i) (qcoord_le v i) (norm_nonneg _) hK

end
end SlabHeat3D
