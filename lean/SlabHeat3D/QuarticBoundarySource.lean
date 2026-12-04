import SlabHeat3D.QuarticGradeReturn

namespace SlabHeat3D
open MeasureTheory Function
noncomputable section
variable {n M : ℕ} [NeZero M]

theorem physical_source_momentum_direction (x : Phase n M) (w : Field n M) :
    fderiv ℝ transitSource x (0,w)=Real.sqrt ((n:ℝ)/area M)*
      ((∑ a : Face M,x.2 (left a)*w (left a))-∑ a : Face M,x.2 (right a)*w (right a)) := by
  let Y := fun t : ℝ => x+t • (0,w)
  have hy : HasDerivAt Y (0,w) 0 := by
    simpa only [Y,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const ((0,w):Phase n M)).const_add x)
  have hp (i : Site n M) : HasDerivAt (fun t => (Y t).2 i) (w i) 0 :=
    ((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))).hasFDerivAt.comp_hasDerivAt 0 hy
  have hs (i) : HasDerivAt (fun t => (Y t).2 i^2-1) (2*((Y 0).2 i*w i)) 0 := by
    simpa [mul_assoc] using ((hp i).pow 2).sub_const 1
  have h := (((HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => hs (left a))).sub
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ => hs (right a)))).div_const 2).const_mul (Real.sqrt ((n:ℝ)/area M))
  have h' : HasDerivAt (fun t => transitSource (Y t)) (fderiv ℝ transitSource (Y 0) (0,w)) 0 :=
    (transit_source_temperate.1.differentiable (by simp) (Y 0)).hasFDerivAt.comp_hasDerivAt 0 hy
  have e := h'.unique h
  simp only [Y,zero_smul,add_zero] at e
  rw [e]; simp_rw [←Finset.mul_sum]; ring

def boundaryQuarticSource (x : Phase n M) :=
  Real.sqrt ((n:ℝ)/area M)*((∑ a : Face M,x.2 (left a)*(x.1 (left a))^3)-
    ∑ a : Face M,x.2 (right a)*(x.1 (right a))^3)

/-- Apply the actual first ascent to the normalized boundary source; the
left and right boundary contributions keep their measured orientations. -/
theorem physical_boundary_quartic_source : quarticAscent (transitSource (n:=n) (M:=M))=boundaryQuarticSource := by
  funext x
  have e := physical_source_momentum_direction x (fun i => (x.1 i)^3)
  rw [fderiv_phase_sum] at e
  simpa only [Prod.fst,Prod.snd,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,quarticAscent,boundaryQuarticSource] using e

theorem boundary_quartic_polynomial : ParityPolynomial (Phase n M) 4 boundaryQuarticSource := by
  rw [←physical_boundary_quartic_source]; exact physical_quartic_ascent_degree transit_source_polynomial

theorem physical_boundary_fourth_ascent {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) :
    let B := transitSource (n:=n) (M:=M)
    let k := (physical_trial_L2 hν hg hε (physical_transitK_degree ν g ε (n:=n) (M:=M) transit_source_polynomial).temperate).toLp (transitK ν g ε B)
    let w := (physical_trial_L2 hν hg hε (boundary_quartic_polynomial (n:=n) (M:=M)).temperate).toLp boundaryQuarticSource
    gibbsGradeProjection hν hg hε 2 k=((n:ℝ)*ε) • gibbsGradeProjection hν hg hε 2 w := by
  have h := physical_quadratic_fourth_ascent hν hg hε (n:=n) (M:=M) transit_source_polynomial
  dsimp only at h ⊢
  convert h using 2; simp [physical_boundary_quartic_source]

end
end SlabHeat3D
