import SlabHeat3D.Transfer44Integrated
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
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

/-- R14 (125) for the two e_l slots. The first bound is uniform in
frequency and in the lower cut. The limit is taken at fixed η and L. -/
def PositionTail44 (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) : Prop :=
  (∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η L : ℝ,0≤L →
    positionLong44 (W n s) ν (ε n) (F n (W n s) (η/n)) L (B*n) (η/n)≤C) ∧
  ∀ η L : ℝ,0≤L → Tendsto (fun n => if s : 3*ε n<ν^4 then
    positionLong44 (W n s) ν (ε n) (F n (W n s) (η/n)) L (B*n) (η/n)
    else 0) atTop (𝓝 0)

include scale
variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include hd aspect

theorem transfer44_tail (hl : 0<ℓ) (hb : 0≤B) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) {K : ℝ} (k : 0≤K)
    (bound : ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,PairBound (F n (W n s) (η/n)) K)
    (approx : ∀ (x : ℕ → ℝ) (b : ∀ n,0≤x n) (s : ∀ n,3*x n<ν^4),
      Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) →
      ∀ η : ℝ,∃ H,translates44 (fun n =>
        F n (hartreeEnergyRoot n (m n) p zero_le_one (b n) (s n)) (η/n)) H) :
    PositionTail44 (m:=m) p a B F := by
  constructor
  · have c := positionCost44_nonneg K p
    refine ⟨(ℓ+1)*(B*positionCost44 ν K),by positivity,?_⟩
    filter_upwards [bound,scale.eventually (lt_mem_nhds hl),
      scale.eventually_lt_const (show ℓ<ℓ+1 by linarith)] with n h pos size
    obtain ⟨s,r⟩ := h
    have g : 0<ε n := (a n).lt_of_ne fun e => by simp [←e] at pos
    refine ⟨s,fun η L l => (transfer44_uniform p (a n) s g k (r η) l hb (η/n)).trans ?_⟩
    exact mul_le_mul_of_nonneg_right size.le (mul_nonneg hb c)
  intro η L l
  have u := (flight_coupling_limits a scale).1.const_mul 3
  rw [mul_zero] at u
  have small := u.eventually_lt_const (pow_pos p 4)
  let x := fun n => if 3*ε n<ν^4 then ε n else 0
  have b (n) : 0≤x n := by unfold x; split; exact a n; exact le_rfl
  have s (n) : 3*x n<ν^4 := by unfold x; split; assumption; rw [mul_zero]; positivity
  have v : Tendsto (fun n : ℕ => (n:ℝ)*x n^2) atTop (𝓝 ℓ) :=
    scale.congr' (small.mono fun n h => by simp [x,h])
  obtain ⟨_,w⟩ := approx x b s v η
  apply (transfer44_integrated p b s v hd aspect hl hb w η l).congr'
  filter_upwards [small] with n h
  have eqn (y z : ℝ) (hy : 0≤y) (hz : 0≤z) (sy : 3*y<ν^4) (sz : 3*z<ν^4)
      (g : y=z) : hartreeEnergyRoot n (m n) p zero_le_one hy sy=
        hartreeEnergyRoot n (m n) p zero_le_one hz sz := by subst z; rfl
  rw [dif_pos h,eqn _ _ (b n) (a n) (s n) h (if_pos h)]
  exact congrArg (fun y => positionLong44 (W n h) ν y (F n (W n h) (η/n)) L (B*n) (η/n))
    (if_pos h)

end
end SlabHeat3D.EulerSum
