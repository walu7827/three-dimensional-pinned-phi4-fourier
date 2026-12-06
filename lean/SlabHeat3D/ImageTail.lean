import SlabHeat3D.GridImages
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {M : ℕ} [NeZero M]

def nearImages (H : ℕ) := Finset.Icc (-((H:ℤ)+1)) ((H:ℤ)+1)
def imageMass (r : ℝ) := ∑' j : ℤ,Real.exp (-(r/2)*|(j:ℝ)|)
def imageTail (r K : ℝ) (H M : ℕ) := K*Real.exp (-r*H*M/2)*imageMass r

theorem image_tail_nonneg {K : ℝ} (kp : 0≤K) (r : ℝ) (H M : ℕ) :
    0≤ imageTail r K H M := by
  unfold imageTail imageMass
  exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => (Real.exp_pos _).le))

theorem distant_image_size (x : ZMod M) (H : ℕ) (j : ℤ) (far : j∉nearImages H) :
    ((H:ℝ)*M+|(j:ℝ)|)/2≤|(imageIndex x j:ℝ)| := by
  have m1 : (1:ℝ)≤M := by exact_mod_cast NeZero.pos M
  have xv : (x.val:ℝ)≤M := by exact_mod_cast x.val_lt.le
  have large : (H:ℝ)+2≤|(j:ℝ)| := by
    have e : (H:ℤ)+2≤|j| := by
      simp only [nearImages,Finset.mem_Icc] at far
      rcases le_total 0 j with h|h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast e
  have t := abs_sub_le ((x.val:ℝ)+M*(j:ℝ)) 0 (x.val:ℝ)
  rw [sub_zero,zero_sub,abs_neg] at t
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤M),
    abs_of_nonneg (by positivity : (0:ℝ)≤x.val)] at t
  unfold imageIndex
  push_cast
  nlinarith only [t,xv,mul_le_mul_of_nonneg_left large (show 0≤(M:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr m1) (abs_nonneg (j:ℝ))]

theorem grid_truncation {r K : ℝ} (rp : 0<r) (kp : 0≤K) {f : ℂ → ℂ}
    (hf : StripData r K f) (x : ZMod M) (H : ℕ) :
    ‖gridMean x f-∑ j ∈ nearImages H,modeCoeff f (imageIndex x j)‖≤ imageTail r K H M := by
  let S : Set ℤ := (↑(nearImages H) : Set ℤ)ᶜ
  let a := fun j : ℤ => modeCoeff f (imageIndex x j)
  let w := fun j : ℤ => Real.exp (-(r/2)*|(j:ℝ)|)
  let D := K*Real.exp (-r*H*M/2)
  have dp : 0≤D := by unfold D; positivity
  have ws : Summable w := summable_abs_exponential (half_pos rp)
  have hs : HasSum a (gridMean x f) := grid_image_series rp hf x
  have e := hs.summable.sum_add_tsum_compl (s:=nearImages H)
  rw [hs.tsum_eq] at e
  rw [←e,add_sub_cancel_left]
  have bd (j : S) : ‖a j‖≤D*w j := by
    apply (mode_coefficient_decay rp hf _).trans
    dsimp only [D,w]
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) kp
    linarith only [mul_le_mul_of_nonneg_left (distant_image_size x H j j.property) rp.le]
  have sm := hs.summable.subtype S
  apply (norm_tsum_le_tsum_norm sm.norm).trans
  apply (sm.norm.tsum_le_tsum bd ((ws.subtype S).mul_left D)).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le w S (fun _ => (Real.exp_pos _).le) ws) dp

end
end SlabHeat3D
