import SlabHeat3D.Layer191Bound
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
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

include scale hg in
/-- An integrable frequency majorant for the whole matrix in (119).
Fix the list before choosing it. Repeated packets retain their weights. -/
theorem envelope191 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,PairBound (F n (W n s) β l η) (b η) := by
  have hb := d.le.trans hB
  induction l with
  | nil =>
    obtain ⟨C,cp,h⟩ := face_density_sequence ha d hB ε scale
    let w := fun η : ℝ => C*(1+‖η‖)^(-((3:ℕ):ℝ))
    have i : Integrable w := (integrable_one_add_norm (by norm_num) :
      Integrable (fun η : ℝ => (1+‖η‖)^(-((3:ℕ):ℝ)))).const_mul C
    refine ⟨fun η => w η*(1/2),i.mul_const _,fun η => by unfold w; positivity,
      Eventually.of_forall fun n s η => ?_⟩
    have e : ‖faceAngularDensity n (α*ε n^2) δ B η‖≤w η := by
      unfold w
      rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,←div_eq_mul_inv]
      exact (h n).2.2 η
    simp only [totalInput,bulkSumInput,List.map_nil,List.sum_nil,smul_zero,add_zero]
    exact matrix_pair_mono (input_pair_scale
      (face_hessian_bound (M:=m n) p zero_le_one (a n) s (η/n)) _)
      (mul_le_mul_of_nonneg_right e (by norm_num))
  | cons u l ih =>
    obtain ⟨b,i,bp,h⟩ := ih
    let f := parityPolynomial u.poly
    obtain ⟨G,k⟩ := packet_symbol_bounded f.continuous
    refine ⟨fun η => b η+2*(‖β u η‖*(B*|G|)),
      i.add (((β u).integrable.norm.mul_const _).const_mul _),
      fun η => add_nonneg (bp η) (by positivity),?_⟩
    filter_upwards [h,wrapped_unit g hg,eventually_gt_atTop 0,
      ratio128.norm.eventually_lt_const (show ‖(1:ℂ)‖<2 by norm_num)] with n t unit hn r
    intro s η
    have eq : F n (W n s) β (u::l) η=F n (W n s) β l η+
        ((n:ℂ)/(n+1)) • (β u η • productInput (W n s) (wrappedWindow g n) B η u) := by
      simp only [totalInput,bulkSumInput,List.map_cons,List.sum_cons,smul_add]
      abel
    dsimp only at eq
    rw [eq]
    have op := bulk_hessian_bound (M:=m n) p zero_le_one (a n) hn s hb (abs_nonneg G)
      (packet_hessian_bound unit f.continuous (abs_nonneg G)
        (fun y hy => (k y hy).trans (le_abs_self G))) (η/n)
    exact return_pair_add (t s η) (matrix_pair_mono
      (input_pair_scale (input_pair_scale op (β u η)) ((n:ℂ)/(n+1)))
      (mul_le_mul_of_nonneg_right r.le (by positivity)))

end
end SlabHeat3D.EulerSum
