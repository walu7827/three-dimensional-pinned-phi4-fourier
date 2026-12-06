import SlabHeat3D.Error152Meas
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ} (hl : 0<ℓ)

local notation "Quadₙ" => fun n => Jₙ n → Jₙ n → ℂ

def boardRead152 (R : ∀ n,3*ε n<ν^4 → ℝ → Quadₙ n → ℂ)
    (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Quadₙ n) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then R n s η (F n (W n s) η) else 0

/-- The two vanishing reads in R17 (154) use the same face and packet weights. -/
structure WeightedRead152 (R : ∀ n,3*ε n<ν^4 → ℝ → Quadₙ n → ℂ) : Prop where
  mix : ∀ n (s : 3*ε n<ν^4),0<n → ∀ η A D c d,
    R n s η (c • A+d • D)=c*R n s η A+d*R n s η D
  apply
      (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Jₙ n → Jₙ n → ℂ)
      (input : ∀ n (s : 3*ε n<ν^4),∀ i j,Measurable (fun η => F n (W n s) η i j))
      {d : ℝ} (k : 0≤d)
      (h : ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,PairBound (F n (W n s) η) d)
      {b : ℕ → ℝ → ℂ} (ib : ∀ n,Integrable (b n))
      {w : ℝ → ℝ} (iw : Integrable w) (bw : ∀ n η,‖b n η‖*(1+|η|)≤w η) :
      Fades128 (fun n η => b n η*boardRead152 p a R F n η)

include scale a in
theorem errorBound152_limit (ν B d : ℝ) :
    Tendsto (fun n => errorBound152 ν B d (ε n) n) atTop (𝓝 0) := by
  have e := (flight_coupling_limits a scale).1
  have t := (scale.mul (e.pow 2)).const_mul (B*remCost152 ν d)
  simp only [zero_pow (by decide : 2≠0),mul_zero] at t
  have u : Tendsto (fun n => budget152 ν d (ε n) 0 (B*n)) atTop (𝓝 0) := by
    have j := ((e.const_mul (cost152 ν d)).const_mul 2).add t
    simp only [mul_zero,zero_add] at j
    exact j.congr fun n => by unfold budget152; ring
  let f := fun x : ℝ => Real.sqrt B*polarSize ν (((1+1/ν)*(6*x+6*x))*(1+1/ν))
  have c : Continuous f := by unfold f polarSize; fun_prop
  have j := (c.tendsto 0).comp u
  rw [show f 0=0 by simp [f,polarSize] ] at j
  exact j

def errorFamily152 (B : ℝ) : ∀ n,3*ε n<ν^4 → ℝ → Quadₙ n → ℂ :=
  fun n s η => errorRead152 p (a n) s (B*n) (η/n)

include scale hl in
theorem weightedError152 (hb : 0<B) : WeightedRead152 (m:=m) p a (errorFamily152 p a B) := by
  refine ⟨fun n s hn η => errorRead152_mix p (a n) s hn (by positivity : 0≤B*n) (η/n),?_⟩
  intro F input d k h b ib w iw bw
  let f := boardRead152 p a (errorFamily152 p a B) F
  have v := errorBound152_limit a scale ν B d
  have e : ∀ᶠ n in atTop,Measurable (f n) ∧ ∀ η,‖f n η‖≤errorBound152 ν B d (ε n) n := by
    filter_upwards [fourth_boards p a scale,positive152 a scale hl,h] with n j hp g
    have z : f n=(fun η => errorRead152 p (a n) j.1 (B*n) (η/n) (F n (W n j.1) η)) :=
      funext fun _ => dif_pos j.1
    rw [z]
    exact ⟨errorRead152_meas p (a n) j.1 j.2 (by positivity : 0≤B*n) (input n j.1),
      fun η => errorRead152_bound p (a n) j.1 hp j.2 hb.le k (g j.1 η) (η/n)⟩
  have t (η) : Tendsto (fun n => f n η) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (e.mono fun _ j => j.2 η) v)
  obtain ⟨i,r⟩ := weighted42_limit (f:=f) iw ib bw zero_le_one
    ((e.and (v.eventually_lt_const zero_lt_one)).mono fun n j =>
      ⟨j.1.1,fun η => (j.1.2 η).trans (j.2.le.trans (by simp [abs_nonneg]))⟩) t
  exact fades128_of_norm i r

end
end SlabHeat3D.EulerSum
