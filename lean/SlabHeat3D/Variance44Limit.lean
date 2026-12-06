import SlabHeat3D.Variance44Long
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
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

def tailNorm44 (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) (η L : ℝ) (n : ℕ) :=
  if s : 3*ε n<ν^4 then Real.sqrt (testPower ν 1 (ε n)
    (tailTest44 (W n s) (F n (W n s) (η/n)) L (B*n) (η/n))) else 0

/-- R14 (127). The uniform bound precedes both η and the lower cut.
The decay is a size limsup at fixed η and L. -/
def LongBound44 (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) : Prop :=
  (∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ η L : ℝ,0≤L → tailNorm44 p a B F η L n≤C) ∧
  ∃ D : ℝ,0≤D ∧ ∀ η L : ℝ,0≤L →
    limsup (tailNorm44 p a B F η L) atTop≤D*(1+L)^(-((1:ℝ)/13))

theorem variance44_limit {B : ℝ} {F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n} (x : CrossTail44 p a B F) (y : SixTail44 p a B F)
    (odd : ∀ n (s : 3*ε n<ν^4) (ξ : ℝ) i j,
      F n (W n s) ξ (packetMirror i) (packetMirror j)= -F n (W n s) ξ i j) :
    LongBound44 p a B F := by
  obtain ⟨D,d,u⟩ := x.1
  obtain ⟨⟨C,c,v⟩,w⟩ := y
  have k : 0≤wickBound44 ν := by unfold wickBound44; positivity
  let r := fun L : ℝ => (1+L)^(-((1:ℝ)/13))
  let g := fun η L (n : ℕ) => if s : 3*ε n<ν^4 then
    sixTraces44 (delta44 (W n s) ν (ε n))
      (long44 (W n s) (F n (W n s) (η/n)) L (B*n) (η/n)) else 0
  have e : ∀ᶠ n in atTop,∀ η L : ℝ,0≤L →
      tailNorm44 p a B F η L n≤wickBound44 ν*(D*(13*r L)+g η L n) := by
    filter_upwards [u] with n b
    obtain ⟨s,h⟩ := b
    intro η L l
    unfold tailNorm44 g
    rw [dif_pos s,dif_pos s]
    exact (tail44_power p (a n) s (odd n s _) L (B*n) (η/n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (h η L l).1 le_rfl) k)
  constructor
  · refine ⟨wickBound44 ν*(D*13+C),by positivity,?_⟩
    filter_upwards [e,v] with n h b
    obtain ⟨s,t⟩ := b
    intro η L l
    have q : r L≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    refine (h η L l).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by norm_num) q) d) ?_) k)
    unfold g
    rw [dif_pos s]
    exact t η L l
  refine ⟨wickBound44 ν*(D*13),by positivity,fun η L l => ?_⟩
  have t : Tendsto (g η L) atTop (𝓝 0) := w η L l
  have z := (t.const_add (D*(13*r L))).const_mul (wickBound44 ν)
  rw [add_zero] at z
  have b : ∀ᶠ n in atTop,0≤tailNorm44 p a B F η L n := by
    filter_upwards with n
    unfold tailNorm44
    split <;> positivity
  exact ((limsup_le_limsup (e.mono fun _ h => h η L l)
    (isBoundedUnder_of_eventually_ge b).isCoboundedUnder_le z.isBoundedUnder_le).trans_eq
      z.limsup_eq).trans_eq (by unfold r; ring)

end
end SlabHeat3D.EulerSum
