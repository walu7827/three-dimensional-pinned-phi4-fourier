import SlabHeat3D.New218Uniform
import SlabHeat3D.New218Sum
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

open Classical

include scale hd aspect in
/-- Apply the time-integrated two-new-leg estimate to the actual shifted
tower, with the full factor n ε² from (216) and the original pairing. -/
theorem third_new218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ K i : ℕ,∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Y := piece218 (W n s) (ε n) P Q K H w i
      ‖((n:ℝ)*ε n^2) • read218 p (a n) s B (part218 (W n s) (2*(l+i)+3) latest196 ∘ Y)‖≤δ := by
  intro K i δ dp
  have cd := cw.continuous_deriv (by simp)
  have sd := tsupport_deriv_subset.trans sw
  obtain ⟨c,_,_,_,h⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨d,_,_,_,j⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w) cd
  let C := Real.exp (c*((i:ℝ)+1)^6)*product215 l K i
  let E := Real.exp (d*((i:ℝ)+1)^6)*product215 l K i
  have cp : 0≤C := mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le
  have ep : 0≤E := mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le
  let k := 2*(l+i)+3
  let b := |ℓ|+1
  have bp : 0≤b := by unfold b; positivity
  have lim : ℓ<b := (le_abs_self _).trans_lt (lt_add_one _)
  have np : 0≤countPair218 k := by unfold countPair218; positivity
  let τ := δ/(b*countPair218 k+1)
  have tp : 0<τ := by unfold τ; positivity
  have pay : b*(countPair218 k*τ)≤δ := by
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) tp.le).trans_eq ?_
    exact mul_div_cancel₀ δ (by positivity : b*countPair218 k+1≠0)
  filter_upwards [h,j,scale.eventually_le_const lim,eventually_gt_atTop 0,
    all_rays218 (k:=k) p a scale hd aspect P Q hb (add_nonneg cp ep)
      (damping_pos215 l K (i+1)) tp] with n q z sc hn rays
  obtain ⟨s,q⟩ := q
  obtain ⟨_,z⟩ := z
  refine ⟨s,?_⟩
  intro η F hf x hx y hy
  dsimp only
  let H := start214 (l:=l) y
  let X := state214 (W n s) (ε n) P Q K H
  have t : Curve218 (k:=k) B (C+E) (X w i) (X (deriv w) i) := by
    refine ⟨state_cont214 (W n s) (ε n) P Q K H cd i,
      state_deriv218 (W n s) (ε n) P Q K H cw sw i,?_⟩
    intro r hr
    rcases le_total 0 r with rp|rp
    · have win := mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg (α:=ℝ) n)
      exact ⟨(((q η F hf x hx y hy K r ⟨rp,hr⟩ 0 le_rfl win).2 i).1).trans
        (le_add_of_nonneg_right ep),
        (((z η F hf x hx y hy K r ⟨rp,hr⟩ 0 le_rfl win).2 i).1).trans
        (le_add_of_nonneg_left cp)⟩
    · unfold X
      rw [past_zero214 _ _ _ _ _ _ _ sw i rp,past_zero214 _ _ _ _ _ _ _ sd i rp]
      simp [layerSize,cLength,cMass,add_nonneg cp ep]
  have cy : Continuous (piece218 (W n s) (ε n) P Q K H w i) :=
    continuous_iff_continuousAt.mpr fun r =>
      (piece_deriv218 (W n s) (ε n) P Q K H cw sw i r).continuousAt
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul sc (sum_clock218 p (a n) s hn hb.le cy ?_) (norm_nonneg _) bp).trans pay
  intro e σ hit
  exact (congrArg norm (piece_clock218 p (a n) s P Q K H hn hb.le cw.continuous sw i σ e)).trans_le
    (rays s _ _ t e σ hit)

include scale hd aspect in
/-- R24 §5 (218), third line, for every fixed layer and cutoff. The
tolerance precedes all frequency, seed, phase and board choices. -/
theorem third218 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ K i : ℕ,∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let Z := state214 (W n s) (ε n) P Q K H w
      ‖((n:ℝ)*ε n) • read218 p (a n) s B (same218 (W n s) (2*(l+i)+1) ∘ Z i)‖≤δ := by
  intro K i δ dp
  cases i with
  | zero =>
    filter_upwards [third_zero218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw δ dp] with n h
    obtain ⟨s,h⟩ := h
    exact ⟨s,fun η f hf x hx y hy => h η f hf x hx y hy K⟩
  | succ i =>
    filter_upwards [third_old218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i _ (half_pos dp),
      third_new218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i _ (half_pos dp)] with n q z
    obtain ⟨s,q⟩ := q
    obtain ⟨_,z⟩ := z
    refine ⟨s,?_⟩
    intro η f hf x hx y hy
    have h := q η f hf x hx y hy
    have j := z η f hf x hx y hy
    dsimp only at h j ⊢
    have b := add_le_add h j
    rw [add_halves] at b
    exact (by
      have r := (norm_sub_le _ _).trans b
      rw [add_sub_cancel_right] at r
      exact r)

end
end SlabHeat3D.EulerSum
