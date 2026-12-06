import SlabHeat3D.Down218Read
import SlabHeat3D.Down218Scale
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
/-- R24 (218), first line. The tolerance precedes all physical input
choices and the damping cutoff. The derivative is that of the descent
itself. The input degree is 2l+4 and the output degree is 2l+2. -/
theorem first218 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      ∀ K : ℕ,gradeH1218 B (fun r => down218 (W n s) (2*l+1)
        (state214 (W n s) (ε n) P Q K (start214 (l:=l) y) w 0 r))≤δ*ε n := by
  intro δ dp
  obtain ⟨_,_,e,ez,q⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨_,_,f,fz,v⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q
    (deriv w) (cw.continuous_deriv (by simp))
  let C := downCost218 ν (2*l+1)
  let T := timeFactor218 B (2*l+2)
  have cp : 0≤C := by unfold C downCost218; positivity
  have zero : Tendsto (fun n => T*(C*(|e n|+|f n|))) atTop (𝓝 0) := by
    simpa using ((ez.abs.add fz.abs).const_mul C).const_mul T
  filter_upwards [q,v,small_scale218 a scale lp zero dp,eventually_gt_atTop 0] with n h j small hn
  obtain ⟨s,h⟩ := h
  obtain ⟨_,j⟩ := j
  have sn : 0<Real.sqrt n := by positivity
  refine ⟨s,?_⟩
  intro η F hf x hx y hy K
  rw [mul_div_assoc] at small
  refine (map_bound218 (W n s) (ε n) P Q K (start214 (l:=l) y) hb.le cw sw 0
    (down218 (W n s) (2*l+1)) (by positivity : 0≤C*(|e n|+|f n|)/Real.sqrt n) ?_).trans small
  intro r hr
  have win := mul_nonneg (sub_nonneg.mpr hr.2) (Nat.cast_nonneg (α:=ℝ) n)
  have left := down_read218 (k:=2*l+1) p (a n) s
    ((h η F hf x hx y hy K r hr 0 le_rfl win).1)
  have right := down_read218 (k:=2*l+1) p (a n) s
    ((j η F hf x hx y hy K r hr 0 le_rfl win).1)
  exact ⟨(le_div_iff₀' sn).mpr (left.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) cp)),
    (le_div_iff₀' sn).mpr (right.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) cp))⟩

end
end SlabHeat3D.EulerSum
