import SlabHeat3D.Down220Error
import SlabHeat3D.Down220Join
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
/-- R24 (220), first line, with the actual lower projection of (221). -/
theorem first220 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :

    ∀ K : ℕ,∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let z := wave220 p (a n) s B P Q K H w cw.continuous
      ‖(n:ℝ) • slabRead ν 1 (ε n) B (layerDown p zero_le_one (a n) (z 0))‖≤δ := by
  intro K δ dp
  filter_upwards [descent_error220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K 0 _ (half_pos dp),
    first218 p a scale hd aspect lp hb g hg u l P₀ Q₀ P Q w cw sw _ (tolerance_pos220 ℓ B dp),
    budgets220 (coupling198 a scale) ν (2*l),
    scale.eventually_le_const ((le_abs_self ℓ).trans_lt (lt_add_one _)),eventually_gt_atTop 0]
    with n err lead sm sc hn
  obtain ⟨s,err⟩ := err
  obtain ⟨_,lead⟩ := lead
  refine ⟨s,?_⟩
  intro η f hf x hx y hy
  dsimp only
  let H := start214 (l:=l) y
  have cv := state_cont214 (W n s) (ε n) P Q K H (cw.continuous_deriv (by simp))
  have dx := state_deriv218 (W n s) (ε n) P Q K H cw sw
  let o := fun _ : ℝ => (0 : ComplexSlots (SlabCoord (Site n (m n))) (2*l+2))
  have b := join_descent220 (k:=2*l) p (a n) s hn hb.le sm.2 (cv 0) (dx 0)
    (y:=o) (z:=o) continuous_const (fun r => hasDerivAt_const r 0)
  have h := slab_read_smul p zero_le_one (a n) hn B 0
    (0 : ℝ → Lp ℂ 2 (gibbs n (m n) ν 1 (ε n)))
  simp only [zero_smul] at h
  have eq : gradeMap213 (k:=2*l) p (a n) s ∘ o=0 := funext fun _ => map_zero _
  rw [eq,h,smul_zero,add_zero] at b
  simp only [o,add_zero] at b
  rw [layerDown,funext (block_state220 p (a n) s B P Q K H w cw.continuous 0 (2*(l+0)))]
  exact b.trans (pay220 (a n) dp sc (err η f hf x hx y hy) (lead η f hf x hx y hy K))

include scale hd aspect in
/-- The descending term of the second line of (220), before combining
with the same-degree block. Retain the full return and its sign. -/
theorem adjacent220 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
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
      let z := wave220 p (a n) s B P Q K H w cw.continuous
      ‖(n:ℝ) • slabRead ν 1 (ε n) B (layerDown p zero_le_one (a n) (z (i+1)))+
        ((n:ℝ)*ε n^2) • slabRead ν 1 (ε n) B (fun r =>
          complexObservable p zero_le_one (a n) (W n s) (slots203 (Z i r) (ret218 (W n s) B)))‖≤δ := by
  intro K i δ dp
  filter_upwards [descent_error220 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K (i+1) _ (half_pos dp),
    second218 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K i _ (tolerance_pos220 ℓ B dp),
    budgets220 (coupling198 a scale) ν (2*(l+i)+2),
    scale.eventually_le_const ((le_abs_self ℓ).trans_lt (lt_add_one _)),eventually_gt_atTop 0]
    with n err lead sm sc hn
  obtain ⟨s,err⟩ := err
  obtain ⟨_,lead⟩ := lead
  refine ⟨s,?_⟩
  intro η f hf x hx y hy
  dsimp only
  let H := start214 (l:=l) y
  have cv := state_cont214 (W n s) (ε n) P Q K H (cw.continuous_deriv (by simp))
  have dx := state_deriv218 (W n s) (ε n) P Q K H cw sw
  let Z := state214 (W n s) (ε n) P Q K H w
  let A := ε n • grade214 (ret218 (W n s) B) (2*(l+i)+3)
  have b := (join_descent220 (k:=2*(l+i)+2) p (a n) s hn hb.le sm.2 (cv (i+1)) (dx (i+1))
    (y:=A ∘ Z i) (A.continuous.comp (cv i))
    (fun r => A.hasFDerivAt.comp_hasDerivAt r (dx i r))).trans
    (pay220 (a n) dp sc (err η f hf x hx y hy) (lead η f hf x hx y hy))
  have eq : slabRead ν 1 (ε n) B (gradeMap213 (k:=2*(l+i)+2) p (a n) s ∘ (A ∘ Z i))=
      ε n • slabRead ν 1 (ε n) B (fun r =>
        complexObservable p zero_le_one (a n) (W n s) (slots203 (Z i r) (ret218 (W n s) B))) := by
    rw [←slab_read_smul p zero_le_one (a n) hn]
    apply congrArg (slabRead ν 1 (ε n) B)
    funext r
    change gradeMap213 (k:=2*(l+i)+2) p (a n) s
      (ε n • slots203 (Z i r) (ret218 (W n s) B))=_
    rw [map_smul,grade_eq213]
    rfl
  rw [eq,smul_smul,show (n:ℝ)*ε n*ε n=(n:ℝ)*ε n^2 by ring] at b
  rw [layerDown,funext (block_state220 p (a n) s B P Q K H w cw.continuous (i+1) (2*(l+(i+1))))]
  exact b

end
end SlabHeat3D.EulerSum
