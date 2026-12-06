import SlabHeat3D

/-! Regression at an individual face. At d=2 the right reservoir is cold.
The complementary hot reservoir contributes four to the instantaneous
diffusion of its squared momentum. Both values use the original kick. -/
open SlabHeat3D MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
variable {n M : ℕ} [NeZero M]

private def coord (s : Site n M) : Phase n M →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) s).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem halfH (x v : Phase n M) (s : Site n M) :
    fderiv ℝ (fun y => fderiv ℝ (fun z : Phase n M => (z.2 s)^2) y v) x v/2=(v.2 s)^2 := by
  let c := coord (n:=n) (M:=M) s
  have he (y) : fderiv ℝ (fun z : Phase n M => (z.2 s)^2) y v = c y*c v + c y*c v := by
    change fderiv ℝ (fun z => (c z)^2) y v=_
    simp only [pow_two]; change fderiv ℝ ((⇑c)*(⇑c)) y v=_
    rw [(c.hasFDerivAt.mul c.hasFDerivAt).fderiv]; rfl
  simp_rw [he]
  have h := (c.hasFDerivAt.mul_const (c v)).add (c.hasFDerivAt.mul_const (c v)) (x:=x)
  change fderiv ℝ ((fun y => c y*c v)+(fun y => c y*c v)) x v/2=_
  rw [h.fderiv]; change (c v*c v+c v*c v)/2=(c v)^2; ring

omit [NeZero M] in
private theorem face_kick (hn : 0<n) (i : BathPort M) (a w : BathPort M → ℝ) :
    (scaledPortKick (n:=n) a w).2 (heatSite i)=a i*w i := by
  have h : (0:Fin (n+1)) ≠ Fin.last n := by intro he; have := congrArg Fin.val he; change 0=n at this; omega
  rcases i with ⟨b,i⟩; cases b <;> simp [scaledPortKick,heatSite,left,right,h,Ne.symm h]

private theorem port_var (i : BathPort M) : (∫ w : BathPort M → ℝ,(w i)^2 ∂reservoirNormals M)=1 := by
  have hl := (measurePreserving_eval (fun _ : BathPort M => gaussianReal 0 1) i).hasLaw
  have hv := variance_of_integral_eq_zero (μ:=gaussianReal 0 1) (X:=id) measurable_id.aemeasurable
    (integral_id_gaussianReal (μ:=0) (v:=1))
  exact (hl.integral_comp (f:=fun u : ℝ => u^2) (measurable_id.pow_const 2).aestronglyMeasurable).trans
    (hv.symm.trans variance_id_gaussianReal)

example (hn : 0<n) (a : Face M) (x : Phase n M) :
    let v := scaledPortKick (n:=n) (M:=M) (portAmp 2)
    let H := fun (s : Site n M) => ∫ w,
      fderiv ℝ (fun y => fderiv ℝ (fun z : Phase n M => (z.2 s)^2) y (v w)) x (v w)/2 ∂reservoirNormals M
    H (left a)=4 ∧ H (right a)=0 := by
  intro v H
  have e (i : BathPort M) : H (heatSite i)=(portAmp 2 i)^2 := by
    dsimp only [H,v]; simp_rw [halfH,face_kick hn,mul_pow]
    rw [integral_const_mul,port_var,mul_one]
  constructor
  · have h := e (false,a); norm_num [heatSite,portAmp,Real.sq_sqrt] at h; exact h
  · simpa [heatSite,portAmp] using e (true,a)

end
