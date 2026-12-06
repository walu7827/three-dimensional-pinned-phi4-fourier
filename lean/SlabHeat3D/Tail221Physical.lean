import SlabHeat3D.Tail221Bounds
import SlabHeat3D.Tail221Truncate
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
/-- R24 §6 after (221). Fix the auxiliary parameters, then choose a
large finite truncation, then increase the board size. Every retained
layer includes the descent from its successor. -/
theorem physical221 (lp : 0<ℓ) (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) :
    ∀ K : ℕ,∀ t : ℝ,0<t → ∀ᶠ J : ℕ in atTop,
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) l).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) l →
      ∀ y,y=x ∨ y=slots203 x (board211 P₀ Q₀ (energyDriftMatrix (W n s))ᵀ) →
      let H := start214 (l:=l) y
      let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
      ‖F (fun r => complexObservable p zero_le_one (a n) (W n s) (w r • y))+
        ∑ i ∈ Finset.range J,F (same221 p (a n) s B P Q K H w cw.continuous i-
          down221 p (a n) s B P Q K H w cw.continuous (i+1))‖≤t := by
  intro K t tp
  obtain ⟨d,dp,ds,q⟩ := bounds221 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K
  filter_upwards [truncate221 dp ds tp] with J cut
  filter_upwards [q,balance221 p a scale hd aspect lp hb g hg u l P₀ Q₀ P Q w cw sw K _ (half_pos tp),
    window_count_top.eventually (eventually_ge_atTop J),eventually_gt_atTop 0] with n q b h hn
  obtain ⟨s,q⟩ := q
  obtain ⟨_,b⟩ := b
  refine ⟨s,fun η f hf x hx y hy => ?_⟩
  dsimp only
  let H := start214 (l:=l) y
  let F := slabRead (n:=n) (M:=m n) ν 1 (ε n) B
  let S := same221 p (a n) s B P Q K H w cw.continuous
  let D := down221 p (a n) s B P Q K H w cw.continuous
  have j : J≤last221 K n := h.trans (Nat.le_add_left ..)
  have e := q η f hf x hx y hy
  refine cut _ j _ (fun i => F (S i-D (i+1))) (F (S (last221 K n))) ?_
    (e _ le_rfl).1 (b η f hf x hx y hy)
  intro i hi
  dsimp only [F,S,D]
  rw [split_read221 p (a n) s B P Q K H w cw.continuous hn hb.le]
  exact (norm_sub_le ..).trans (add_le_add (e i hi.le).1 (e (i+1) hi).2)

end
end SlabHeat3D.EulerSum
