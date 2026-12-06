import SlabHeat3D.ImpactContinuity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

private def rayAngle (w : WaveCircle) : ℝ := (AddCircle.equivIco (2*π) 0 w).val

private theorem ray_angle_coe (w : WaveCircle) : (rayAngle w:WaveCircle)=w :=
  (AddCircle.equivIco (2*π) 0).symm_apply_apply w

private theorem ray_angle_sin (w : WaveCircle) :
    (fourier 1 w).im=Real.sin (rayAngle w) := by
  have e := normal_carrier (n:=1) (Fin.last 1) (rayAngle w)
  simp only [Fin.val_last,Nat.cast_one,one_mul,ray_angle_coe] at e
  rw [e,Complex.exp_ofReal_mul_I_im]

theorem face_impact_cont_at {ν : ℝ} (hν : 0<ν) (ℓ l q : ℝ) (s : Bool)
    {x : PacketPoint} (hx : (fourier 1 x.2.1).im≠0) :
    ContinuousAt (fun y => faceImpactSymbol ν ℓ l q y s) x := by
  have nz : x.2.1≠((0:ℝ):WaveCircle) := by
    intro e
    apply hx
    rw [e,AddCircle.coe_zero,fourier_one]
    simp
  have c : ContinuousAt (fun y : PacketPoint => rayAngle y.2.1) x :=
    continuous_subtype_val.continuousAt.comp ((AddCircle.continuousAt_equivIco _ _ nz).comp (f:=fun y : PacketPoint => y.2.1)
      (continuous_snd.fst.continuousAt))
  have d : Continuous (fun y : PacketPoint => limitingNormalMass ν y.2.2.1 y.2.2.2) := by
    unfold limitingNormalMass
    fun_prop
  rw [ray_angle_sin] at hx
  apply (impact_symbol_cont_at d.continuousAt c continuous_fst.continuousAt
    (limit_mass_positive hν _ _) hx ℓ l q s).congr_of_eventuallyEq
  have a : ContinuousAt (fun y : PacketPoint => Real.sin (rayAngle y.2.1)) x :=
    Real.continuous_sin.continuousAt.comp c
  filter_upwards [a.eventually_ne hx] with y hy
  have e := face_impact_symbol_ray ν y.1 ℓ l q hy y.2.2.1 y.2.2.2 s
  rw [ray_angle_coe] at e
  exact e

/-- The matrix L of R6 immediately before (51), indexed in the original
energy coordinates. The position is periodized in the Fejér integral. -/
def faceMatrixEntry (ν ℓ l q : ℝ) (i j : Bool) (x : PacketPoint) :=
  polarSymbol (faceImpactSymbol ν ℓ l q x) i j

theorem face_matrix_bound {ν : ℝ} (hν : 0<ν) (ℓ l q : ℝ)
    (i j : Bool) (x : PacketPoint) : ‖faceMatrixEntry ν ℓ l q i j x‖≤1 := by
  have a (s u : Bool) : ‖energyPolar s u‖≤1 := by
    have p : 1≤Real.sqrt 2 := by norm_num
    unfold energyPolar
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_one (by positivity)]
    cases u <;> cases s <;> simp [p]
  have b (s : Bool) :
      ‖faceImpactSymbol ν ℓ l q x s*energyPolar s i*conj (energyPolar s j)‖≤1/2 := by
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (by positivity) (a s j)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (a s i)).trans (face_impact_bound hν ℓ l q x s))
  rw [faceMatrixEntry,polarSymbol,Fintype.sum_bool]
  exact (norm_add_le _ _).trans ((add_le_add (b true) (b false)).trans_eq (by norm_num))

theorem face_matrix_regular {ν : ℝ} (hν : 0<ν) (ℓ l q : ℝ) (i j : Bool) :
    ∀ᵐ t ∂frameLaw,ContinuousAt (faceMatrixEntry ν ℓ l q i j) (framePoint t) := by
  filter_upwards [frame_nongrazing] with t ht
  obtain ⟨k,e,hk⟩ := ht
  have h : (fourier 1 (framePoint t).2.1).im≠0 := by
    have a := normal_carrier (n:=1) (Fin.last 1) k
    simp only [Fin.val_last,Nat.cast_one,one_mul] at a
    change (fourier 1 t.1).im≠0
    rw [←e,a,Complex.exp_ofReal_mul_I_im]
    exact hk
  unfold faceMatrixEntry polarSymbol
  simp only [Fintype.sum_bool]
  exact (((face_impact_cont_at hν ℓ l q true h).mul continuousAt_const).mul continuousAt_const).add
    (((face_impact_cont_at hν ℓ l q false h).mul continuousAt_const).mul continuousAt_const)

end
end SlabHeat3D
