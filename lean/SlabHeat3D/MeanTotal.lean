import SlabHeat3D.MeanInputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {α δ : ℝ}
local notation "wₙ" => wrappedWindow g

include scale hl hd aspect hg in
theorem bulk151 (hb : 0≤B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) :
    Reads151 W ν ε B (fun n η => Matrix.of (bulkSumInput (W n) (wₙ n) B η β l)) := by
  induction l with
  | nil =>
    simp only [bulkSumInput,List.map_nil,List.sum_nil]
    exact Reads151.zero
  | cons u l ih =>
    have q := packet151 p a s scale hd aspect hl g hg hb (parityPolynomial u.poly)
      (slab_test_mirror (parity_polynomial_smooth u.poly).1)
    have k := (norm_nonneg _).trans ((β u).norm_le_seminorm ℝ 0)
    exact (q.smul (fun _ η => β u η) k
      (Eventually.of_forall fun _ η => (β u).norm_le_seminorm ℝ η)).add ih

include scale hl hd aspect hg in
/-- Keep the actual frequency weight and n/(n+1) of (119). The
scalar weights need only be bounded when applying packet separation. -/
theorem total151 (ha : 0<α) (d : 0<δ) (hb : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    Reads151 W ν ε B (fun n η => Matrix.of
      (totalInput (W n) (wₙ n) (α*ε n^2) δ B η β l)) := by
  obtain ⟨c,k,z⟩ := face_density_sequence ha d hb ε scale
  have f := face151 (B:=B) p a s scale hl (clock_transverse_growth hd m aspect)
  have b := bulk151 p a s scale hd aspect hl g hg (d.le.trans hb) β l
  have r := ratio128.norm.eventually_lt_const (show ‖(1:ℂ)‖<2 by norm_num)
  refine (f.smul (fun n => faceAngularDensity n (α*ε n^2) δ B) k ?_).add
    (b.smul (fun n _ => (n:ℂ)/(n+1)) (by norm_num : (0:ℝ)≤2) (r.mono fun _ h _ => h.le))
  exact Eventually.of_forall fun n η => ((z n).2.2 η).trans
    (div_le_self k (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg η))))

end
end SlabHeat3D.EulerSum
