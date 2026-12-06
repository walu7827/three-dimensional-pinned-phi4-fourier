import SlabHeat3D.Limit222Fixed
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
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {α δ : ℝ}
local notation "X" => fun n l => ComplexSlots (SlabCoord (Site n (m n))) (layerPred l+3)

private theorem finite222 {a : ℂ} {b : ℕ → ℂ} {v : ℕ → ℝ} {C t : ℝ}
    (tp : 0<t) (J : ℕ) (h : ‖a+∑ i ∈ range J,b i‖≤t/2)
    (q : ∀ i ∈ range J,‖b i‖≤t/(2*((J:ℝ)+1))+C*v i) :
    ‖a‖≤t+C*(∑ i ∈ range J,v i) := by
  have r : ‖a‖≤t/2+∑ i ∈ range J,(t/(2*((J:ℝ)+1))+C*v i) := by
    have k := norm_sub_le (a+∑ i ∈ range J,b i) (∑ i ∈ range J,b i)
    rw [add_sub_cancel_right] at k
    exact k.trans (add_le_add h ((norm_sum_le ..).trans (sum_le_sum q)))
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at r
  have u : (J:ℝ)*(t/(2*((J:ℝ)+1)))≤t/2 := by
    field_simp
    linarith
  linarith

include scale hd aspect in
theorem cut222 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (l : ℕ) (P₀ Q₀ P Q : RealPoly211)
    (w : ℝ → ℂ) (cw : ContDiff ℝ ∞ w) (sw : tsupport w ⊆ Ioo 0 B) (K : ℕ)
    (y : ∀ n,X n l) (hy : inputs222 p a B g u l P₀ Q₀ y)
    (lp : 0<ℓ) (ap : 0≤α) (dp : 0≤δ)
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ) :
    ∀ t : ℝ,0<t → ∀ᶠ J : ℕ in atTop,∀ᶠ n in atTop,
      target222 p a B l y w n≤t+gradeCost220 B*Real.exp (α*B)*
        (∑ i ∈ range J,weight222 l K ℓ δ i*norm222 B α (path222 p a l P Q K y w n i)) := by
  intro t tp
  filter_upwards [physical221 p a scale hd aspect lp hb g hg u l P₀ Q₀ P Q w cw sw K _
    (half_pos tp)] with J h
  filter_upwards [h,hy,(eventually_all_finset (range J)).mpr (fun i _ =>
    fixed222 p a scale hd aspect hb g hg u l P₀ Q₀ P Q w cw sw K y hy lp ap dp approx i
      (show 0<t/(2*((J:ℝ)+1)) by positivity))] with n b input q
  obtain ⟨s,η,f,hf,x,hx,hy'⟩ := input
  obtain ⟨_,b⟩ := b
  unfold target222
  refine finite222 tp J (b:=term222 p a B l P Q K y w cw.continuous n) ?_ q
  simp only [term222,dif_pos s,root_eq222 p a n s]
  exact b η f hf x hx (y n) hy'

end
end SlabHeat3D.EulerSum
