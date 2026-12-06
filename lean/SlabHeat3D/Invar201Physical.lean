import SlabHeat3D.Invar201Sequence
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "K₀" => fun n s β l η j => Subtype.val (slabV195 (W n s) B (η/n) (halfSlots (F n (W n s) β l η)) j)

include scale hd aspect hg in
/-- R23 (201) on the two separate inputs of (111), before their clock
weights. The tensor and dual constants are independent of n and η. -/
theorem r23_201 (hb : 0<B) (u : FixedProduct (ℓ*B)) (j : ℕ) :
    ∃ C L : ℝ,0≤C ∧ 0≤L ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        let A := W n s
        let V := fun f => (slabV195 A B (η/n) (halfSlots f) j).val
        dualEstimate201 (n:=n) (M:=m n) p (a n) s B η (layerPred j+2) L ∧
        tensorEstimate201 A η (V (faceHessian A (η/n))) C ∧
        tensorEstimate201 A η (V (productInput A (wrappedWindow g n) B η u)) C := by
  obtain ⟨K,L,kp,lp,h⟩ := board201 p a scale hd aspect hb j
  let f := parityPolynomial u.poly
  obtain ⟨G,k⟩ := packet_symbol_bounded f.continuous
  let b := max (1/2:ℝ) (B*|G|)
  have bp : 0≤b := (by norm_num : (0:ℝ)≤1/2).trans (le_max_left ..)
  refine ⟨K*b,L,mul_nonneg kp bp,lp,?_⟩
  filter_upwards [h,wrapped_unit g hg,eventually_gt_atTop 0] with n t unit hn
  obtain ⟨s,v⟩ := t
  refine ⟨s,fun η => ⟨(v η).1,(v η).2 _ b bp ?_,(v η).2 _ b bp ?_⟩⟩
  · exact matrix_pair_mono (face_hessian_bound p zero_le_one (a n) s (η/n)) (le_max_left ..)
  · exact matrix_pair_mono (bulk_hessian_bound p zero_le_one (a n) hn s hb.le (abs_nonneg G)
      (packet_hessian_bound unit f.continuous (abs_nonneg G)
        (fun y hy => (k y hy).trans (le_abs_self G))) (η/n)) (le_max_right ..)

include scale hd aspect hg in
/-- Recombine (111) with the original clocks. Only the tensor carries
the integrable envelope. The source retains its independent dual bound. -/
theorem r23_201_total (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧ ∃ L : ℝ,0≤L ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,
        dualEstimate201 (n:=n) (M:=m n) p (a n) s B η (layerPred j+2) L ∧
        tensorEstimate201 (W n s) η (K₀ n s β l η j) (b η) := by
  obtain ⟨K,L,kp,lp,h⟩ := board201 p a scale hd aspect (d.trans_le hB) j
  obtain ⟨w,i,wp,bound⟩ := envelope191 (m:=m) p a scale g hg ha d hB β l
  refine ⟨fun η => K*w η,i.const_mul _,fun η => mul_nonneg kp (wp η),L,lp,?_⟩
  filter_upwards [h,bound] with n t r
  obtain ⟨s,v⟩ := t
  exact ⟨s,fun η => ⟨(v η).1,(v η).2 _ _ (wp η) (r s η)⟩⟩

end
end SlabHeat3D.EulerSum
