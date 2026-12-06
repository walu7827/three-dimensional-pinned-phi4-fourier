import SlabHeat3D.Low152Bound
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

include scale hd aspect hg hl
theorem bulkLow152 (hb : 0≤B) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) :
    ∃ w : ℝ → ℝ,Integrable w ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,
      ‖lowValue152 p (a n) s (B*n) (η/n) (bulkSumInput (W n s) (wrappedWindow g n) B η β l)‖≤
        w η := by
  induction l with
  | nil =>
    refine ⟨fun _ => 0,integrable_zero _ _ _,?_⟩
    filter_upwards [fourth_boards p a scale] with n j
    intro s η
    have e := lowValue152_mix (M:=m n) p (a n) s j.2 (by positivity : 0≤B*n) (η/n) 0 0 0 0
    simp only [zero_smul,add_zero,zero_mul] at e
    simp [bulkSumInput,e]
  | cons u l ih =>
    obtain ⟨w,i,r⟩ := ih
    obtain ⟨d,k,b,_⟩ := smooth_bulk_tail p hd hb ε m a scale aspect g hg (parityPolynomial u.poly)
      (slab_test_mirror (parity_polynomial_smooth u.poly).1)
    refine ⟨fun η => ‖β u η‖*lowDom152 ν B d (|ℓ|+1)+w η,
      ((β u).integrable.norm.mul_const _).add i,?_⟩
    filter_upwards [fourth_boards p a scale,positive152 a scale hl,b,r,
      scale.eventually_le_const (show ℓ < |ℓ|+1 by linarith [le_abs_self ℓ])] with n j hp h ih size
    intro s η
    let V := W n s
    let X := productInput V (wrappedWindow g n) B η u
    let Y := bulkSumInput V (wrappedWindow g n) B η β l
    have m₀ : ‖energyOp (Matrix.of X)‖≤d := h.choose_spec η
    have q : PairBound X d := row_frame_pair (frame44_op (A:=Matrix.of X) m₀)
    have t := lowValue152_dom p (a n) s j.2 hp hb k q size (η/n)
    have e : bulkSumInput V (wrappedWindow g n) B η β (u::l)=β u η • X+(1:ℂ) • Y := by
      simp [bulkSumInput,X,Y]
    rw [e,lowValue152_mix p (a n) s j.2 (by positivity : 0≤B*n),one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left t (norm_nonneg _)) (ih s η)

def boardLow152 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    lowValue152 p (a n) s (B*n) (η/n)
      (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l)
  else 0

include scale hd aspect hg hl
theorem lowEnvelope152 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) :
    ∃ v : ℝ → ℝ,Integrable v ∧ ∀ᶠ n in atTop,∀ η,‖boardLow152 (m:=m) p a g α δ B β l n η‖≤v η := by
  have hb := d.le.trans hB
  obtain ⟨w,iw,r⟩ := bulkLow152 p a scale hd aspect g hg hl hb β l
  obtain ⟨C,_,b⟩ := face_density_sequence ha d hB ε scale
  let D := lowDom152 ν B (1/2) (|ℓ|+1)
  have dp : 0≤D := by
    have := cost152_nonneg ν (1/2)
    unfold D lowDom152 lowCost152 forceCost152
    positivity
  let u := fun η : ℝ => C*(1+‖η‖)^(-((3:ℕ):ℝ))
  have i : Integrable u := (integrable_one_add_norm (by norm_num) :
    Integrable (fun η : ℝ => (1+‖η‖)^(-((3:ℕ):ℝ)))).const_mul C
  let v := fun η => u η*D+w η
  have iv : Integrable v := (i.mul_const D).add iw
  let f := boardLow152 (m:=m) p a g α δ B β l
  refine ⟨v,iv,?_⟩
  · filter_upwards [fourth_boards p a scale,positive152 a scale hl,r,
      scale.eventually_le_const (show ℓ < |ℓ|+1 by linarith [le_abs_self ℓ])] with n h hp k size
    obtain ⟨s,hn⟩ := h
    have e : f n=(fun η => lowValue152 p (a n) s (B*n) (η/n) (F n (W n s) β l η)) :=
      funext fun _ => dif_pos s
    change ∀ η,‖f n η‖≤v η
    rw [e]
    intro η
    have z : ‖faceAngularDensity n (α*ε n^2) δ B η‖≤u η := by
      unfold u
      rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,←div_eq_mul_inv]
      exact (b n).2.2 η
    have q : ‖(n:ℂ)/(n+1)‖≤1 := by
      rw [norm_div,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)),
        abs_of_pos (by positivity : 0<(n:ℝ)+1)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have t := lowValue152_dom p (a n) s hn hp hb (by norm_num : (0:ℝ)≤1/2)
      (face_hessian_bound (n:=n) (M:=m n) p zero_le_one (a n) s (η/n)) size (η/n)
    simp only [totalInput,lowValue152_mix p (a n) s hn (by positivity : 0≤B*n)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right z dp))
      ((mul_le_of_le_one_left (norm_nonneg _) q).trans (k s η))

end
end SlabHeat3D.EulerSum
