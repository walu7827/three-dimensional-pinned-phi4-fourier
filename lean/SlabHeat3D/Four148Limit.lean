import SlabHeat3D.Four148Read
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

def boardMixed148 (L : ℕ → ℝ) (B : ℝ)
    (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Jₙ n → Jₙ n → ℂ) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    mixedRead148 r (W n s) ν (ε n) (L n) (B*n) (η/n) (F n (W n s) η)
  else 0

variable {R : ℝ} (hd : 0≤R) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤R*m n)
include scale lo hi hd aspect
theorem weightedMixed148 (hr : r=2 ∨ r=3) (hb : 0≤B)
    (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Jₙ n → Jₙ n → ℂ)
    (input : ∀ n (s : 3*ε n<ν^4),∀ i j,Measurable (fun η => F n (W n s) η i j))
    {d : ℝ} (k : 0≤d)
    (h : ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,PairBound (F n (W n s) η) d)
    {b : ℕ → ℝ → ℂ} (ib : ∀ n,Integrable (b n))
    {w : ℝ → ℝ} (iw : Integrable w) (bw : ∀ n η,‖b n η‖*(1+|η|)≤w η) :
    Fades128 (fun n η => b n η*boardMixed148 p a r L B F n η) := by
  let f := boardMixed148 p a r L B F
  obtain ⟨E,C,ep,_,c,decay⟩ := slab_position_decay p hb hd
  let D := fun n : ℕ => Real.sqrt B*(Real.sqrt (returnGramCost ν*2)*
    (ε n*fourCost148 ν C d r*13))
  have v : Tendsto D atTop (𝓝 0) := by
    have q := (flight_coupling_limits a scale).1.const_mul
      (Real.sqrt B*Real.sqrt (returnGramCost ν*2)*fourCost148 ν C d r*13)
    rw [mul_zero] at q
    exact q.congr fun n => by unfold D; ring
  have e : ∀ᶠ n in atTop,Measurable (f n) ∧ ∀ η,‖f n η‖≤D n := by
    filter_upwards [fourth_boards p a scale,hi,h,aspect,
      (flight_coupling_limits a scale).1.eventually_le_const ep] with n j u g ar sm
    have z : f n=(fun η => mixedRead148 r (W n j.1) ν (ε n) (L n) (B*n) (η/n) (F n (W n j.1) η)) :=
      funext fun _ => dif_pos j.1
    rw [z]
    refine ⟨mixedMeas148 p (a n) j.1 r j.2 (by positivity : 0≤B*n) (L n) (input n j.1),fun η => ?_⟩
    exact mixedRead148_bound p (a n) j.1 r j.2 hb (lo n) u c
      (fun t ht => decay n (m n) ar (ε n) (a n) sm j.1 t ht.1 ht.2) hr k (g j.1 η) (η/n)
  have t (η) : Tendsto (fun n => f n η) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (e.mono fun _ j => j.2 η) v)
  obtain ⟨i,r⟩ := weighted42_limit (f:=f) iw ib bw zero_le_one
    ((e.and (v.eventually_lt_const zero_lt_one)).mono fun n j =>
      ⟨j.1.1,fun η => (j.1.2 η).trans (j.2.le.trans (by simp [abs_nonneg]))⟩) t
  exact fades128_of_norm i r

end
end SlabHeat3D.EulerSum
