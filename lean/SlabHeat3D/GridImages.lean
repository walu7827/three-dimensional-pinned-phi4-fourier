import SlabHeat3D.StripSeries
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {M : ℕ} [NeZero M]

def gridMean (x : ZMod M) (f : ℂ → ℂ) :=
  (∑ k : ZMod M,ZMod.stdAddChar (-(k*x))*f (transverseFrequency k))/(M:ℂ)

def imageIndex (x : ZMod M) (j : ℤ) : ℤ := x.val+(M:ℤ)*j

theorem grid_frequency (k : ZMod M) (n : ℤ) :
    Complex.exp ((n:ℂ)*transverseFrequency k*I)=ZMod.stdAddChar ((n:ZMod M)*k) := by
  rw [show (n:ZMod M)*k=n • k from (zsmul_eq_mul ..).symm,AddChar.map_zsmul_eq_zpow,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ←Complex.exp_int_mul]
  congr 1
  unfold transverseFrequency
  push_cast; ring

theorem grid_selector (x : ZMod M) (n : ℤ) (v : ℂ) :
    (∑ k : ZMod M,ZMod.stdAddChar (-(k*x))*(v*Complex.exp ((n:ℂ)*transverseFrequency k*I)))/(M:ℂ)=
      if (n:ZMod M)=x then v else 0 := by
  have one (k : ZMod M) :
      ZMod.stdAddChar (-(k*x))*(v*Complex.exp ((n:ℂ)*transverseFrequency k*I))=
      v*ZMod.stdAddChar (((n:ZMod M)-x)*k) := by
    rw [grid_frequency,mul_left_comm,←AddChar.map_add_eq_mul]
    congr 2; ring
  simp_rw [one]
  rw [←Finset.mul_sum]
  split
  next h =>
    have nz : (M:ℂ)≠0 := by exact_mod_cast (NeZero.ne M)
    simp [h,ZMod.card,mul_div_cancel_right₀ _ nz]
  next h =>
    have e : (∑ k,ZMod.stdAddChar (((n:ZMod M)-x)*k))=0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M (sub_ne_zero.mpr h))
    rw [e,mul_zero,zero_div]

theorem image_index_cast (x : ZMod M) (j : ℤ) : (imageIndex x j : ZMod M)=x := by
  simp [imageIndex]

theorem image_index_range (x : ZMod M) (n : ℤ) :
    n∈Set.range (imageIndex x) ↔ (n:ZMod M)=x := by
  constructor
  · rintro ⟨j,rfl⟩; exact image_index_cast x j
  · intro h
    have e : ((n-(x.val:ℤ):ℤ):ZMod M)=0 := by simp [h]
    obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
    exact ⟨j,by unfold imageIndex; omega⟩

/-- Exact aliases with the sign of the original face character. The
representative is in [0,M), so no choice at the antipode is necessary. -/
theorem grid_image_series {r K : ℝ} (rp : 0<r) {f : ℂ → ℂ} (hf : StripData r K f) (x : ZMod M) :
    HasSum (fun j : ℤ => modeCoeff f (imageIndex x j)) (gridMean x f) := by
  have inj : Function.Injective (imageIndex x) := by
    intro i j e
    exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne M) : (M:ℤ)≠0) (add_left_cancel e)
  have sum := (hasSum_sum (s:=univ) (fun k _ =>
    (strip_fourier_series rp hf (transverseFrequency k)).mul_left (ZMod.stdAddChar (-(k*x))))).div_const (M:ℂ)
  simp_rw [grid_selector] at sum
  have cut := (inj.hasSum_iff (fun n hn => if_neg (mt (image_index_range x n).mpr hn))).mpr sum
  simpa only [Function.comp_def,image_index_cast,if_true] using cut

end
end SlabHeat3D
