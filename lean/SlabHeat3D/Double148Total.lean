import SlabHeat3D.Double148Inputs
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
variable {B : ℝ} {L : ℕ → ℝ} (lo : ∀ n,0≤L n) (hi : ∀ᶠ n in atTop,L n≤B*n)
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

include scale lo hi hd aspect hg
theorem bulkDouble148 (hb : 0≤B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) :
    Fades128 (boardDouble148 (m:=m) p a L B (fun n V η => bulkSumInput V (wrappedWindow g n) B η β l)) := by
  induction l with
  | nil =>
    have z : Fades128 (fun _ _ => 0) :=
      ⟨Eventually.of_forall fun _ => integrable_zero _ _ _,by simp⟩
    apply z.congr
    filter_upwards [fourth_boards p a scale] with n h
    intro η
    simp only [boardDouble148,dif_pos h.1,bulkSumInput,List.map_nil,List.sum_nil]
    exact (map_zero (doubleMap148 (M:=m n) p (a n) h.1 h.2
      (by positivity : 0≤B*n) (L n) (η/n))).symm
  | cons u l ih =>
    have k := packetDouble148 p a scale lo hi hd aspect g hg hb (parityPolynomial u.poly)
      (slab_test_mirror (parity_polynomial_smooth u.poly).1) (β u)
    apply (k.add ih).congr
    filter_upwards [fourth_boards p a scale] with n h
    intro η
    simp only [boardDouble148,dif_pos h.1]
    exact (doubleLinear148 (M:=m n) p (a n) h.1 h.2 (by positivity : 0≤B*n)
      (L n) (η/n) (β u η) (productInput (W n h.1) (wrappedWindow g n) B η u)
      (bulkSumInput (W n h.1) (wrappedWindow g n) B η β l)).symm

/-- The actual (119) input, with the original weights and n/(n+1).
The two-gap part disappears for each fixed test before removing the list.
The lower cut may move with the board. -/
theorem r17_double_total {α δ : ℝ} (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    Fades128 (boardDouble148 (m:=m) p a L B (fun n V η =>
      totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l)) := by
  have hb := d.le.trans hB
  have b := faceDouble148 (m:=m) p a scale lo hi ha d hB
  have c := bulkDouble148 p a scale lo hi hd aspect g hg hb β l
  apply (b.add (c.mul ratio128)).congr
  filter_upwards [fourth_boards p a scale] with n h
  intro η
  simp only [boardDouble148,dif_pos h.1,totalInput]
  let f := doubleMap148 (M:=m n) p (a n) h.1 h.2 (by positivity : 0≤B*n) (L n) (η/n)
  let x := faceHessian (W n h.1) (η/n)
  let y := bulkSumInput (W n h.1) (wrappedWindow g n) B η β l
  let b := faceAngularDensity n (α*ε n^2) δ B η
  let c := (n:ℂ)/(n+1)
  change b*f x+c*f y=f (b • x+c • y)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

end
end SlabHeat3D.EulerSum
