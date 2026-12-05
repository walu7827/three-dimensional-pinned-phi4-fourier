import SlabHeat3D.CircleImpact
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

theorem impact_term_norm {d k : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (X ℓ l q : ℝ) (s : Bool) (i : ℕ) :
    ‖impactTerm d X ℓ k l q s i‖=(1-wallReflectivity d k)/2*wallReflectivity d k^i := by
  have a := wall_reflectivity_nonneg d k
  have b := wall_reflectivity_lt_one hd hk
  rw [impactTerm,norm_mul,impact_factor_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr b.le) (pow_nonneg a _)) (by norm_num))]
  ring

/-- The total variation bound in R6 (45), including perfect absorption. -/
theorem impact_symbol_bound {d k : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (X ℓ l q : ℝ) (s : Bool) :
    ‖impactSymbol d X ℓ k l q s‖≤1/2 := by
  have h := wall_reflectivity_lt_one hd hk
  have g := (hasSum_geometric_of_lt_one (wall_reflectivity_nonneg d k) h).mul_left
    ((1-wallReflectivity d k)/2)
  have u : HasSum (fun i => ‖impactTerm d X ℓ k l q s i‖) (1/2) := by
    simp_rw [impact_term_norm hd hk]
    rwa [show (1-wallReflectivity d k)/2*(1-wallReflectivity d k)⁻¹=(1:ℝ)/2 by
      have := sub_pos.mpr h
      field_simp] at g
  exact (norm_tsum_le_tsum_norm u.summable).trans_eq u.tsum_eq

theorem limit_mass_positive {ν : ℝ} (hν : 0<ν) (y z : WaveCircle) :
    0<limitingNormalMass ν y z := by
  have h (w : WaveCircle) : (fourier 1 w).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  unfold limitingNormalMass
  linarith [sq_pos_of_pos hν,h y,h z]

theorem face_impact_bound {ν : ℝ} (hν : 0<ν) (ℓ l q : ℝ) (x : PacketPoint) (s : Bool) :
    ‖faceImpactSymbol ν ℓ l q x s‖≤1/2 := by
  rcases x with ⟨X,w,y,z⟩
  obtain ⟨k,_,e⟩ := AddCircle.eq_coe_Ico w
  subst w
  by_cases h : Real.sin k=0
  · have a := normal_carrier (n:=1) (Fin.last 1) k
    simp only [Fin.val_last,Nat.cast_one,one_mul] at a
    simp only [faceImpactSymbol,a,Complex.exp_ofReal_mul_I_im,h,if_true,norm_zero]
    norm_num
  rw [face_impact_symbol_ray _ _ _ _ _ h]
  exact impact_symbol_bound (limit_mass_positive hν y z) h _ _ _ _ _

end
end SlabHeat3D
