import SlabHeat3D.QuarticBoundarySource

namespace SlabHeat3D
open MeasureTheory
noncomputable section
variable {n M : ℕ} [NeZero M]

theorem physical_face_gradient_of_source (hn : 0<n) (i : BathPort M) (x : Phase n M) :
    transitFaceGradient i transitSource x=2*(n:ℝ)*transitFaceWeight i x := by
  classical
  have h : (0:Fin (n+1))≠Fin.last n := by
    intro e; have he := congrArg Fin.val e; change 0=n at he; omega
  have hA : 0<Real.sqrt (area M) := by apply Real.sqrt_pos.mpr; unfold area; have := NeZero.pos M; positivity
  have sq := Real.sq_sqrt (Nat.cast_nonneg n : 0≤(n:ℝ))
  have hdir (s : Site n M) := physical_source_momentum_direction x (Pi.single s 1)
  rcases i with ⟨b,a⟩
  cases b <;> simp only [transitFaceGradient,transitFaceWeight,heatSite,Bool.false_eq_true,
    if_false,if_true,one_mul,neg_one_mul,momentumD,momentumDirection,hdir,Real.sqrt_div (Nat.cast_nonneg n)]
    <;> simp [Pi.single_apply,left,right,h,Ne.symm h,mul_ite]
    <;> field_simp <;> rw [sq] <;> ring

/-- The Gibbs squared norm of the original transit source grows exactly
like n; a uniform bound on its effective inverse image requires more
than a bounded operator norm alone. -/
theorem physical_transit_source_norm_sq (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) :
    (∫ x : Phase n M,transitSource x^2 ∂gibbs n M ν g ε)=(n:ℝ) := by
  have h := physical_transit_source_pair (n:=n) (M:=M) hν hg hε transit_source_temperate
  simp only [←sq] at h
  rw [h]
  have e (x : Phase n M) (i : BathPort M) : transitFaceWeight i x*transitFaceGradient i transitSource x=
      (2*(n:ℝ))*transitFaceWeight i x^2 := by rw [physical_face_gradient_of_source hn]; ring
  simp_rw [e,←Finset.mul_sum]
  rw [integral_const_mul,physical_transit_face_norm hν hg hε]; ring

end
end SlabHeat3D
