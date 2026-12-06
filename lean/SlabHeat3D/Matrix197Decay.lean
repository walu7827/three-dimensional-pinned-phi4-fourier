import SlabHeat3D.Matrix197Norm
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

open scoped Matrix.Norms.L2Operator

include scale hd aspect in
/-- R22 §5, used for the tail in R23 (203). The majorant is integrable
on the positive half-line, but the matrix estimate is only asserted on
the original crossing window. It includes K_q at time zero. -/
theorem r22_kernel_decay (hb : 0≤B+1) :
    ∃ C : ℝ,0≤C ∧ IntegrableOn (fun t : ℝ => C*(1+t)^(-((7:ℝ)/6))) (Ioi 0) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
        ‖kernel197 (W n s) 0 false‖≤C ∧
        ∀ t ∈ Icc (0:ℝ) ((B+1)*n),‖kernel197 (W n s) t true‖≤C*(1+t)^(-((7:ℝ)/6)) := by
  obtain ⟨E,L,ep,_,lp,decay⟩ := slab_position_decay p hb hd
  obtain ⟨H,_,size⟩ := board190_scale a scale
  let F := (readingScale ν)^2*(1/ν^2)^2
  have fp : 0≤F := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨F*L,mul_nonneg fp lp.le,?_,?_⟩
  · have h := ((measurePreserving_add_left volume (1:ℝ)).integrableOn_comp_preimage
      (Homeomorph.addLeft (1:ℝ)).measurableEmbedding).mpr
        (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7/6:ℝ)< -1) zero_lt_one)
    rw [show (fun x : ℝ => 1+x) ⁻¹' Set.Ioi 1=Set.Ioi 0 by ext; simp] at h
    exact Integrable.const_mul h _
  filter_upwards [size,aspect,growing_coupling_small ep H,fourth_boards p a scale]
    with n z ar small board
  obtain ⟨s,_⟩ := board
  have h (t : ℝ) (ht : 0≤t) (win : t≤(B+1)*n) (b : Bool) :
      ‖kernel197 (W n s) t b‖≤F*L*(1+t)^(-((7:ℝ)/6)) := by
    rw [mul_assoc]
    exact (kernel_norm197 p (a n) s ht b).trans (mul_le_mul_of_nonneg_left
      (decay n (m n) ar _ (a n) (small _ z) s t ht win) fp)
  refine ⟨s,?_,fun t ht => h t ht.1 ht.2 true⟩
  simpa using h 0 le_rfl (mul_nonneg hb (Nat.cast_nonneg n)) false

end
end SlabHeat3D.EulerSum
