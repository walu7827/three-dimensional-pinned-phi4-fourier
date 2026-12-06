import SlabHeat3D.Down220Clock
import SlabHeat3D.Down220Scale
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
/-- The actual R22 (195) error is negligible after multiplication
by n, in the original Gibbs clock at every fixed layer of (221).
Use (217) for the state and again for its actual velocity. -/
theorem descent_error220 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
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
      ‖(n:ℝ) • slabRead ν 1 (ε n) B (defect220 p (a n) s (2*(l+i)) ∘ Z i)‖≤δ := by
  intro K i δ dp
  have cd := cw.continuous_deriv (by simp)
  obtain ⟨c,_,_,_,u₁⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw.continuous
  obtain ⟨d,_,_,_,u₂⟩ := physical217 p a scale hd aspect hb g hg u l P₀ Q₀ P Q (deriv w) cd
  let k := 2*(l+i)
  let A := fun c : ℝ => Real.exp (c*((i:ℝ)+1)^6)*product215 l K i
  let T := fun c : ℝ => Real.exp (c*((i:ℝ)+1)^6)*(product215 l K i/q215 l K i)*delay193 0
  have ap (z) : 0≤A z := mul_nonneg (Real.exp_pos _).le (product_pos215 ..).le
  have tp (z) : 0≤T z := mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (product_pos215 ..).le (q_pos215 ..).le)) (delay193_pos le_rfl).le
  let L := fun z n => loss220 ν k (A z) (T z) n (ε n)
  have lp (z n) : 0≤L z n := loss_pos220 ν k (ap z) (tp z) n (a n)
  have ez := coupling198 a scale
  have lim (z) : Tendsto (L z) atTop (𝓝 0) := loss_limit220 ez ν k (A z) (T z)
  have small := (scale.mul_const (clockCost220 B)).mul ((lim c).add (lim d))
  rw [add_zero,mul_zero] at small
  filter_upwards [u₁,u₂,budgets220 ez ν k,small.eventually_le_const dp,eventually_gt_atTop 0]
    with n q j sm pay hn
  obtain ⟨s,q⟩ := q
  obtain ⟨_,j⟩ := j
  refine ⟨s,?_⟩
  intro η f hf x hx y hy
  dsimp only
  let H := start214 (l:=l) y
  let D := defect220 (n:=n) (M:=m n) p (a n) s k
  have sym := seed_sym214 (W n s) B (η/n) (halfSlots f) P₀ Q₀ hx hy
  have err : 0≤ε n^2*(L c n+L d n) := mul_nonneg (sq_nonneg _) (add_nonneg (lp ..) (lp ..))
  have b := clock_bound220 p (a n) hn hb.le
    (D.continuous.comp (state_cont214 (W n s) (ε n) P Q K H cd i))
    (fun r => D.hasFDerivAt.comp_hasDerivAt r
      (state_deriv218 (W n s) (ε n) P Q K H cw sw i r)) err
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n)]
  refine (mul_le_mul_of_nonneg_left (b ?_) (Nat.cast_nonneg n)).trans (le_trans (le_of_eq ?_) pay)
  · intro r hr
    have win := mul_nonneg (sub_nonneg.mpr hr.2) (Nat.cast_nonneg (α:=ℝ) n)
    exact ⟨(loss_bound220 (k:=k) p (a n) s hn sm.1 sm.2
      (state_sym214 (W n s) (ε n) P Q K H w cw.continuous sym i r) (tp c)
      ((q η f hf x hx y hy K r hr 0 le_rfl win).2 i)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (lp d n)) (sq_nonneg _)),
      (loss_bound220 (k:=k) p (a n) s hn sm.1 sm.2
      (state_sym214 (W n s) (ε n) P Q K H (deriv w) cd sym i r) (tp d)
      ((j η f hf x hx y hy K r hr 0 le_rfl win).2 i)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (lp c n)) (sq_nonneg _))⟩
  · ring

end
end SlabHeat3D.EulerSum
