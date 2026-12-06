import SlabHeat3D.Poly211Phase
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
open scoped SchwartzMap FourierTransform
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

include scale hd aspect in
/-- Both (111) inputs before their outer clock weights. The same
constants cover the original triangle and the pure phase in the last
interval, uniformly in η. The dual bound is for the actual source. -/
theorem inputs211 (hb : 0<B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (u : FixedProduct (ℓ*B)) (j : ℕ) :
    ∃ b L : ℝ,0≤b ∧ 0≤L ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
      dualEstimate201 (n:=n) (M:=m n) p (a n) s B η (layerPred j+2) L ∧
      ∀ f,f=faceHessian (W n s) (η/n) ∨
        f=productInput (W n s) (wrappedWindow g n) B η u →
      ∀ x,x=(slabV195 (W n s) B (η/n) (halfSlots f) j).val ∨
        x=phaseV211 (W n s) B (η/n) (halfSlots f) j →
      tensorEstimate201 (W n s) η x b := by
  obtain ⟨_,L,_,lp,dual⟩ := board201 p a scale hd aspect hb j
  obtain ⟨E,C,ep,_,cp,decay⟩ := slab_position_decay p (show 0≤B+1 by linarith) hd
  obtain ⟨H,hp,size⟩ := board190_scale a scale
  let F := parityPolynomial u.poly
  obtain ⟨G,k⟩ := packet_symbol_bounded F.continuous
  let r := max (1/2:ℝ) (B*|G|)
  have rp : 0≤r := (by norm_num : (0:ℝ)≤1/2).trans (le_max_left ..)
  have tp : 0≤tensorCost201 ν B C j := by
    apply le_trans _ (le_max_right ..)
    have : 0≤threeCost ν C := Real.sqrt_nonneg _
    positivity
  refine ⟨tensorCost201 ν B C j*(Real.sqrt 2*(r/2)),L,by positivity,lp,?_⟩
  filter_upwards [dual,wrapped_unit g hg,eventually_gt_atTop 0,aspect,size,
    growing_coupling_small ep H] with n d unit hn ar h sm
  obtain ⟨s,v⟩ := d
  refine ⟨s,fun η => ⟨(v η).1,?_⟩⟩
  intro f hf x hx
  have b : PairBound f r := by
    rcases hf with rfl|rfl
    · exact matrix_pair_mono (face_hessian_bound p zero_le_one (a n) s (η/n)) (le_max_left ..)
    · exact matrix_pair_mono (bulk_hessian_bound p zero_le_one (a n) hn s hb.le (abs_nonneg G)
        (packet_hessian_bound unit F.continuous (abs_nonneg G)
          (fun y hy => (k y hy).trans (le_abs_self G))) (η/n)) (le_max_right ..)
  have w := mul_le_mul_of_nonneg_left (pair_size201 rp b) tp
  have q : tensorEstimate201 (W n s) η x (tensorCost201 ν B C j*layerSize (halfSlots f)) := by
    rcases hx with rfl|rfl
    · exact tensor201 p (a n) s hn hb cp.le
        (fun t ht => decay n (m n) ar _ (a n) (sm _ h) s t ht.1 ht.2) (η/n) (halfSlots f) j
    · exact phase_tensor211 p (a n) s hn hb cp.le
        (fun t ht => decay n (m n) ar _ (a n) (sm _ h) s t ht.1 ht.2) η (halfSlots f) j
  exact ⟨q.1.trans w,q.2.trans (mul_le_mul_of_nonneg_left w (by positivity))⟩

end
end SlabHeat3D.EulerSum
