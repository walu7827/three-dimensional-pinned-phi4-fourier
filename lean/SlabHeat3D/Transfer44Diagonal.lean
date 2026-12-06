import SlabHeat3D.Opposite44Translations
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

/-- RMS of the position half of the diagonal, with physical site
volume. The other output can be moved to these labels before pairing. -/
def rms44 (A : Mat) :=
  (Real.sqrt Vol)⁻¹*cLength (fun i : S => A (.inl i) (.inl i))

theorem rms44_nonneg (A : Mat) : 0≤rms44 A :=
  mul_nonneg (by positivity) (coeff_nonneg _)

theorem rms44_compare (A B : Mat) : rms44 A≤rowGap Vol A B+rms44 B := by
  have d : cLength (fun i : S => A (.inl i) (.inl i)-B (.inl i) (.inl i))≤rowHS (A-B) := by
    apply (sq_le_sq₀ (coeff_nonneg _) (row_hs_nonneg _)).mp
    rw [c_length_sq,cMass,row_hs_sq,Fintype.sum_sum_type]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _))
    exact sum_le_sum fun i _ => single_le_sum
      (f:=fun j => ‖(A-B) (.inl i) j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (Sum.inl i : J))
  have h := coeff_add (fun i : S => A (.inl i) (.inl i)-B (.inl i) (.inl i))
    (fun i : S => B (.inl i) (.inl i))
  simp only [Pi.add_def,sub_add_cancel] at h
  unfold rms44 rowGap
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (h.trans (add_le_add d le_rfl)) (by positivity)

/-- The maximum entry bound turns the absolute mean of (94) into the
mean square needed before the two remaining rows are put back. -/
theorem rms44_square {A : Mat} {K : ℝ} (k : 0≤K) (h : ReturnFrame A K) :
    rms44 A≤Real.sqrt (K*absDiag44 A) := by
  rw [←Real.sqrt_sq (rms44_nonneg A)]
  apply Real.sqrt_le_sqrt
  rw [rms44,mul_pow,inv_pow,Real.sq_sqrt slab_volume_pos.le,c_length_sq,cMass,
    absDiag44,←mul_div_assoc,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr slab_volume_pos.le)
  rw [Fintype.sum_sum_type]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)) k)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((row_frame_pair h).entry _ _) (norm_nonneg _)

end
end SlabHeat3D.EulerSum
