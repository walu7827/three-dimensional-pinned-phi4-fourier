import SlabHeat3D.Quartic148Read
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
variable {B : ℝ} {L : ℕ → ℝ} (lo : ∀ n,0≤L n) (hi : ∀ᶠ n in atTop,L n≤B*n)

variable (r : ℕ)

def boardQuartic148 (L : ℕ → ℝ) (B : ℝ)
    (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Jₙ n → Jₙ n → ℂ) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    quarticRead148 r (W n s) ν (ε n) (L n) (B*n) (η/n) (F n (W n s) η)
  else 0

/-- Common input for summing the face and packet tests in (119).
Each contraction must prove this with its own estimate from R17 §2. -/
structure WeightedQuartic148 (L : ℕ → ℝ) (B : ℝ) : Prop where
  apply
      (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Jₙ n → Jₙ n → ℂ)
      (input : ∀ n (s : 3*ε n<ν^4),∀ i j,Measurable (fun η => F n (W n s) η i j))
      {d : ℝ} (k : 0≤d)
      (h : ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,PairBound (F n (W n s) η) d)
      {b : ℕ → ℝ → ℂ} (ib : ∀ n,Integrable (b n))
      {w : ℝ → ℝ} (iw : Integrable w) (bw : ∀ n η,‖b n η‖*(1+|η|)≤w η) :
      Fades128 (fun n η => b n η*boardQuartic148 p a r L B F n η)

variable {R : ℝ} (hd : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
include scale lo hi hd aspect
theorem weightedLeft148 (hb : 0<B) : WeightedQuartic148 (m:=m) p a 0 L B := by
  constructor
  intro F input d k h b ib w iw bw
  let f := boardQuartic148 p a 0 L B F
  obtain ⟨E,C,ep,_,c,decay⟩ := slab_position_decay p hb.le hd
  let D := fun n : ℕ => Real.sqrt B*(Real.sqrt (slotGram148 ν 4*24)*
    (leftCost148 ν C d*ε n^2*Real.sqrt (B*n)))
  have v : Tendsto D atTop (𝓝 0) := by
    have q := ((scale.mul ((flight_coupling_limits a scale).1.pow 2)).const_mul B).sqrt
    have z := q.const_mul (Real.sqrt B*Real.sqrt (slotGram148 ν 4*24)*leftCost148 ν C d)
    simp only [zero_pow (by decide : 2≠0),mul_zero,Real.sqrt_zero] at z
    refine z.congr fun n => ?_
    change _*Real.sqrt (B*((n:ℝ)*ε n^2*ε n^2))=D n
    rw [show B*((n:ℝ)*ε n^2*ε n^2)=B*n*(ε n^2)^2 by ring,
      Real.sqrt_mul (by positivity : 0≤B*n),Real.sqrt_sq (sq_nonneg _)]
    unfold D
    ring
  have e : ∀ᶠ n in atTop,Measurable (f n) ∧ ∀ η,‖f n η‖≤D n := by
    filter_upwards [fourth_boards p a scale,hi,h,aspect,
      (flight_coupling_limits a scale).1.eventually_le_const ep] with n j u g ar sm
    have z : f n=(fun η => quarticRead148 0 (W n j.1) ν (ε n) (L n) (B*n) (η/n) (F n (W n j.1) η)) :=
      funext fun _ => dif_pos j.1
    rw [z]
    refine ⟨quarticMeas148 p (a n) j.1 0 j.2 (by positivity : 0≤B*n) (L n) (input n j.1),fun η => ?_⟩
    exact quarticRead148_bound p (a n) j.1 j.2 hb (lo n) u c
      (fun t ht => decay n (m n) ar (ε n) (a n) sm j.1 t ht.1 ht.2) k (g j.1 η) (η/n)
  have t (η) : Tendsto (fun n => f n η) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (e.mono fun _ j => j.2 η) v)
  obtain ⟨i,r⟩ := weighted42_limit (f:=f) iw ib bw zero_le_one
    ((e.and (v.eventually_lt_const zero_lt_one)).mono fun n j =>
      ⟨j.1.1,fun η => (j.1.2 η).trans (j.2.le.trans (by simp [abs_nonneg]))⟩) t
  exact fades128_of_norm i r

end
end SlabHeat3D.EulerSum
