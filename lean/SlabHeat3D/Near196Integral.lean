import SlabHeat3D.Near196Physical
import SlabHeat3D.Near196Scale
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
local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)

include scale hd aspect hg in
/-- R22 (196) in the frequency integral preceding (199), with the original layer weight. -/
theorem discard_integral196 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0<j)
    (hl : 0<ℓ) (inv : MatchesTime ℓ B β) :
    Fades128 (fun n η => if s : 3*ε n<ν^4 then
      discarded196 p (a n) s B η j (x₀ n s β l η) else 0) := by
  let D₀ := fun n η => if s : 3*ε n<ν^4 then
      discarded196 p (a n) s B η j (x₀ n s β l η) else 0
  let R := fun n η => if s : 3*ε n<ν^4 then response196 p (a n) s B η (K₀ n s β l η j) else 0
  obtain ⟨point,b,ib,_,dom⟩ := r22_196 p a scale hd aspect g hg ha d hB β l j hj
  obtain ⟨H,hp,u⟩ := board190_scale a scale
  have hb := d.le.trans hB
  have i : ∀ᶠ n in atTop,Integrable (D₀ n) := by
    filter_upwards [fourth_boards p a scale] with n h
    obtain ⟨s,hn⟩ := h
    have hz : 0≤α*ε n^2 := mul_nonneg ha.le (sq_nonneg _)
    have stop (t : ℝ) (ht : B≤t) :
        (∫ η,portPhase η t*faceAngularDensity n (α*ε n^2) δ B η)=0 := by
      simp_rw [mul_comm (portPhase _ _)]
      exact (face_angular_inversion n hz d hB t (hb.trans ht)).trans
        (face_record_clock_stop _ _ hB ht)
    simp only [D₀,dif_pos s]
    exact integrable196 p (a n) s hn hb j (fun η => x₀ n s β l η)
      (late148_total p (a n) s hn hl hb (wrappedWindow g n) β inv l _ δ
        (face_angular_integrable n hz d hB) stop)
  have bound : ∀ᶠ n in atTop,∀ η,‖D₀ n η‖≤H^j*‖R n η‖ := by
    filter_upwards [fourth_boards p a scale,u] with n h q
    obtain ⟨s,hn⟩ := h
    intro η
    simp only [D₀,R,dif_pos s,scale196 p (a n) s hn,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (a n),abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (a n) (Real.sqrt_nonneg _)) q j) (norm_nonneg _)
  have hp' := zero_le_one.trans hp
  have z (η) : Tendsto (fun n => D₀ n η) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have t := (tendsto_zero_iff_norm_tendsto_zero.mp (point η)).const_mul (H^j)
    rw [mul_zero] at t
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (bound.mono fun _ h => h η) t
  have t := tendsto_integral_filter_of_dominated_convergence
    («F»:=D₀) (f:=fun _ => (0:ℂ)) (fun η => H^j*b η)
    (i.mono fun _ h => h.aestronglyMeasurable)
    (by
      filter_upwards [bound,dom] with n x y
      exact ae_of_all _ fun η =>
        (x η).trans (mul_le_mul_of_nonneg_left (y η) (pow_nonneg hp' _)))
    (ib.const_mul _) (ae_of_all _ z)
  rw [integral_zero] at t
  exact ⟨i,t⟩
end
end SlabHeat3D.EulerSum
