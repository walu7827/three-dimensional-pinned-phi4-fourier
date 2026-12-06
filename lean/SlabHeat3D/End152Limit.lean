import SlabHeat3D.End152Weights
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
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η =>
  totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

def boardInitial152 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    initial152 p (a n) s (B*n) (η/n)
      (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l)
  else 0

include scale hd aspect hg hl
theorem r17_initial152 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    Fades128 (boardInitial152 (m:=m) p a g α δ B β l) := by
  have hb := d.le.trans hB
  obtain ⟨w,iw,r⟩ := bulkEnvelope152 p a scale hd aspect g hg hl hb β l
  obtain ⟨C,_,b⟩ := face_density_sequence ha d hB ε scale
  let D := faceCost152 ν B (1/2)
  have dp : 0≤D := by
    have := cost152_nonneg ν (1/2)
    unfold D faceCost152
    positivity
  let u := fun η : ℝ => C*(1+‖η‖)^(-((3:ℕ):ℝ))
  have i : Integrable u := (integrable_one_add_norm (by norm_num) :
    Integrable (fun η : ℝ => (1+‖η‖)^(-((3:ℕ):ℝ)))).const_mul C
  let v := fun η => u η*D+w η
  have iv : Integrable v := (i.mul_const D).add iw
  let f := boardInitial152 (m:=m) p a g α δ B β l
  have j : ∀ᶠ n in atTop,Integrable (f n) ∧ ‖∫ η,f n η‖≤ε n*(∫ η,v η) := by
    filter_upwards [fourth_boards p a scale,positive152 a scale hl,r] with n h hp k
    obtain ⟨s,hn⟩ := h
    have e : f n=(fun η => initial152 p (a n) s (B*n) (η/n) (F n (W n s) β l η)) :=
      funext fun _ => dif_pos s
    rw [e]
    refine ⟨initial152_integrable p (a n) s hn _
      (input152_late p (a n) s hn hl (mul_nonneg ha.le (sq_nonneg _)) d hB _ β inv l),?_⟩
    rw [←integral_const_mul]
    apply norm_integral_le_of_norm_le (iv.const_mul _)
    filter_upwards with η
    have z : ‖faceAngularDensity n (α*ε n^2) δ B η‖≤u η := by
      unfold u
      rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_eq_abs,←div_eq_mul_inv]
      exact (b n).2.2 η
    have q : ‖(n:ℂ)/(n+1)‖≤1 := by
      rw [norm_div,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)),
        abs_of_pos (by positivity : 0<(n:ℝ)+1)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have t := initial152_bound p (a n) s hp hb (by norm_num : (0:ℝ)≤1/2)
      (face_hessian_bound (n:=n) (M:=m n) p zero_le_one (a n) s (η/n)) (η/n)
    simp only [totalInput,initial152_mix p (a n) s hn]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add ((mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right z (mul_nonneg hp.le dp)))
      ((mul_le_of_le_one_left (norm_nonneg _) q).trans (k s η))).trans_eq ?_
    change u η*(ε n*D)+ε n*w η=ε n*(u η*D+w η)
    ring
  refine ⟨j.mono fun _ h => h.1,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (j.mono fun _ h => h.2)
    (by simpa only [zero_mul] using (flight_coupling_limits a scale).1.mul_const (∫ η,v η))

end
end SlabHeat3D.EulerSum
