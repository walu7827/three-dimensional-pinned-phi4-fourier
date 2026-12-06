import SlabHeat3D.FourthInputs
import SlabHeat3D.FourthLinear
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

include scale
variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include hd aspect

variable (hl : 0<ℓ)
include hl

variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {α δ : ℝ}
local notation "w" => wrappedWindow g
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  totalInput V (w n) (α*ε n^2) δ B η β l

include hg

theorem fourth_bulk_sum (hb : 0<B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) :
    Fades128 (boardFourth (m:=m) p a B (fun n V η => bulkSumInput V (w n) B η β l)) := by
  induction l with
  | nil =>
    have z : Fades128 (fun _ _ => 0) :=
      ⟨Eventually.of_forall fun _ => integrable_zero _ _ _,by simp⟩
    apply z.congr
    filter_upwards [fourth_boards p a scale] with n h
    intro η
    simp only [boardFourth,dif_pos h.1,bulkSumInput,List.map_nil,List.sum_nil]
    exact (fourth_read_zero p (a n) h.1).symm
  | cons u l ih =>
    have k := fourth_packet p a scale hd aspect hl hb g hg (parityPolynomial u.poly)
      (slab_test_mirror (parity_polynomial_smooth u.poly).1) (β u)
    apply (k.add ih).congr
    filter_upwards [fourth_boards p a scale] with n h
    intro η
    simp only [boardFourth,dif_pos h.1]
    have b := product_input_sign (M:=m n) p (a n) h.1 (w n) B η u
    have c := bulk_sum_sign (M:=m n) p (a n) h.1 (w n) β B η l
    have t : 0≤B*n := by positivity
    exact ((fourth_read_add (ξ:=η/n) p (a n) h.1 (b.scale (β u η)) c h.2 t).trans
      (congrArg (· + _) (fourth_read_scale p (a n) h.1 b _))).symm

/-- R14 (128) for each fixed finite test of (119), including integrability
before splitting the physical frequency integral. -/
theorem r14_128 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    let q := boardFourth (m:=m) p a B (fun n V => F n V β l)
    (∀ᶠ n in atTop,Integrable (q n)) ∧
    Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)*(∫ η,q n η)) atTop (𝓝 0) := by
  intro q
  have hb := d.trans_le hB
  have b := fourth_face p a scale hd aspect hl ha d hB
  have c := fourth_bulk_sum p a scale hd aspect hl g hg hb β l
  have v : Fades128 q := by
    apply (b.add (c.mul ratio128)).congr
    filter_upwards [fourth_boards p a scale] with n h
    intro η
    simp only [q,boardFourth,dif_pos h.1,totalInput]
    have f : ReturnInput (faceHessian (W n h.1) (η/n)) :=
      ⟨face_hessian_symmetric _ _,face_hessian_mirror p (a n) h.1 _⟩
    have u := bulk_sum_sign (M:=m n) p (a n) h.1 (w n) β B η l
    rw [fourth_read_add p (a n) h.1 (f.scale _) (u.scale _) h.2 (by positivity),
      fourth_read_scale p (a n) h.1 f,fourth_read_scale p (a n) h.1 u]
  exact ⟨v.1,by simpa only [mul_zero] using (prefactor128 a scale).mul v.2⟩

end
end SlabHeat3D.EulerSum
