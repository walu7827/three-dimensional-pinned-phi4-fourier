import SlabHeat3D.Join199Start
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

local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)

local notation "R₀" => fun n => growingWindows B n
local notation "w₀" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)

variable (hl : 0<ℓ)

include hl in
theorem input199 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) {n : ℕ} (s : 3*ε n<ν^4) (hn : 0<n) :
    ∀ v,LatePhaseZero (fun _ => 1) n (B*n) (fun η => x₀ n s β l η v) := by
  have hz : 0≤α*ε n^2 := mul_nonneg ha.le (sq_nonneg _)
  have hb := d.le.trans hB
  apply late148_total p (a n) s hn hl hb (wrappedWindow g n) β inv l _ δ
    (face_angular_integrable n hz d hB)
  intro t ht
  simp_rw [mul_comm (portPhase _ _)]
  exact (face_angular_inversion n hz d hB t (hb.trans ht)).trans
    (face_record_clock_stop _ _ hB ht)

theorem integrate199 {f : ℕ → ℝ → ℂ} {e : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (i : ∀ᶠ n in atTop,Integrable (f n))
    (z : ∀ η,Tendsto (fun n => e n η) atTop (𝓝 0)) (ib : Integrable b)
    (u : ∀ᶠ n in atTop,∀ η,‖f n η‖≤e n η ∧ e n η≤b η) : Fades128 f := by
  have t (η) : Tendsto (fun n => f n η) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (u.mono fun _ h => (h η).1) (z η))
  have v := tendsto_integral_filter_of_dominated_convergence
    («F»:=f) (f:=fun _ => (0:ℂ)) b (i.mono fun _ h => h.aestronglyMeasurable)
    (u.mono fun _ h => ae_of_all _ fun η => (h η).1.trans (h η).2) ib (ae_of_all _ t)
  rw [integral_zero] at v
  exact ⟨i,v⟩

include scale hd aspect hg hl in
/-- R22 (198) under the true frequency integral of (200). -/
theorem initial_limit199 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    Fades128 (fun n η => if s : 3*ε n<ν^4 then
      initialGap199 p (a n) s B η (x₀ n s β l η) else 0) := by
  have hb := d.le.trans hB
  obtain ⟨b,ib,u⟩ := r22_198_dom p a scale hd aspect g hg ha d hB β l
  let e := fun n η => Real.sqrt B*(if s : 3*ε n<ν^4 then
    let V := W n s
    let x := x₀ n s β l η
    let K := nextLayerX V (R₀ n) (w₀ n η) x 1
    let Y := layerY V (R₀ n) (w₀ n η) x 1
    Real.sqrt (testPower ν 1 (ε n)
      (energyAppellTensor V (gibbs n (m n) ν 1 (ε n)) K-
        physicalGrade p zero_le_one (a n) V K-
        (6*(ε n:ℂ)) • physicalGrade p zero_le_one (a n) V (action197 V 0 false Y)))
    else 0)
  refine integrate199 (e:=e) ?_ (fun η => ?_) (ib.const_mul (Real.sqrt B)) ?_
  · filter_upwards [fourth_boards p a scale] with n q
    obtain ⟨s,hn⟩ := q
    simp only [dif_pos s]
    exact initial_integrable199 p (a n) s B hn hb (fun η => x₀ n s β l η)
      (input199 p a g hl ha d hB β inv l s hn)
  · have t := (r22_198 p a scale hd aspect g hg ha d hB β l η).const_mul (Real.sqrt B)
    rw [mul_zero] at t
    exact t
  · filter_upwards [fourth_boards p a scale,u] with n q h
    obtain ⟨s,hn⟩ := q
    intro η
    simp only [e,dif_pos s]
    exact ⟨initial_bound199 p (a n) s B hn hb η (x₀ n s β l η),
      mul_le_mul_of_nonneg_left (h s η) (Real.sqrt_nonneg _)⟩

end
end SlabHeat3D.EulerSum
