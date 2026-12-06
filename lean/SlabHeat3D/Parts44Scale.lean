import SlabHeat3D.Parts44Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "vol" => fun n => slabVolume n (m n)
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

/-- Uniform domination for the original last pair and fixed-frequency
removal of the two endpoints and phase term. The drift integral remains. -/
def RemainingBounds44 (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) : Prop :=
  (∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η L : ℝ,0≤L →
    size44 (remainingTrace44 (W n s) ν (ε n) (F n (W n s) (η/n)) L (B*n) (η/n))≤C) ∧
  ∀ η L : ℝ,0≤L → Tendsto (fun n => if s : 3*ε n<ν^4 then
    let A := F n (W n s) (η/n)
    rowGap (vol n) (remainingTrace44 (W n s) ν (ε n) A L (B*n) (η/n))
      (driftTrace44 (W n s) ν (ε n) A L (B*n) (η/n))
    else 0) atTop (𝓝 0)

include scale
theorem remaining44_scale {B K : ℝ} (hb : 0<B) (k : 0≤K)
    (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n)
    (bound : ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,PairBound (F n (W n s) (η/n)) K) :
    RemainingBounds44 (m:=m) p a B F := by
  constructor
  · have c : 0≤rateCost44 ν K := by
      have := long_rows44_nonneg ν K
      have := gap_cost44_nonneg p
      unfold rateCost44
      positivity
    refine ⟨18*B*(|ℓ|+1)*rateCost44 ν K,by positivity,?_⟩
    filter_upwards [bound,scale.eventually_lt_const
      ((le_abs_self ℓ).trans_lt (lt_add_one |ℓ|))] with n h t
    obtain ⟨s,r⟩ := h
    refine ⟨s,fun η L l => (remaining44_uniform p (a n) s k (r η) l
      (mul_nonneg hb.le (Nat.cast_nonneg n)) (η/n)).trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right t.le (mul_nonneg hb.le c)]
  intro η L l
  have z := (((flight_coupling_limits a scale).1.pow 2).mul_const
    (18*primitiveCost44 ν K*(2+|η| * B)))
  rw [zero_pow (by decide : 2≠0),zero_mul] at z
  refine squeeze_zero' ?_ ?_ z
  · filter_upwards [bound] with n h
    obtain ⟨s,_⟩ := h
    rw [dif_pos s]
    exact mul_nonneg (by positivity) (row_hs_nonneg _)
  · filter_upwards [bound,eventually_gt_atTop (0:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (L/B))] with n h hn t
    obtain ⟨s,r⟩ := h
    have g : L≤B*n := by rw [mul_comm]; exact (div_le_iff₀ hb).mp t
    have e : |η/(n:ℝ)| * (B*n)=|η| * B := by
      rw [abs_div,abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg n)]
      have u : 0<(n:ℝ) := by exact_mod_cast hn
      field_simp
    rw [dif_pos s]
    have w := remaining44_gap p (a n) s k (r η) l g (η/n)
    rw [e] at w
    exact w

end
end SlabHeat3D.EulerSum
