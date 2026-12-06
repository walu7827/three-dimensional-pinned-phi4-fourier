import SlabHeat3D.Transfer44Stack
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

def scaledRead44 (D : Root) (ν ε : ℝ) (A : Mat) (t : ℝ) :=
  size44 (positionTrace44 D (fun i j => delta44 D ν ε i j/(ε:ℂ)^2) A t)

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

/-- The original Gibbs diagonal, with both exchanges and both
uncontracted rows. Only the factor ε² is still outside the time integral. -/
theorem transfer44_point {D : ℝ} (hd : 0≤D)
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n) (hl : 0<ℓ)
    {A : ∀ n,Sqₙ n} {K : ℝ} (h : translates44 A K) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),
      Tendsto (fun n => scaledRead44 (W n) ν (ε n) (A n) (n*t)) atTop (𝓝 0) := by
  obtain ⟨d,r⟩ := r14_position_replacement p
  obtain ⟨_,_,_,b⟩ := h.2 1 zero_lt_one
  filter_upwards [transfer44_both p a s scale (clock_transverse_growth hd m aspect) h T,
    ae_restrict_mem measurableSet_Ioc] with t q ht
  have u := (q.1.add q.2).const_mul (9*(longRows44 ν K*longRows44 ν K*|d|))
  rw [add_zero,mul_zero] at u
  refine tendsto_order.mpr ⟨fun e he => Eventually.of_forall fun _ =>
    he.trans_le (size44_nonneg _),fun e he => ?_⟩
  filter_upwards [b,u.eventually_lt_const (half_pos he),
    r m ε a ℓ D K hl hd h.1 aspect scale _ (half_pos he)] with n v w g
  obtain ⟨_,g⟩ := g
  have k := row_frame_pair v.first
  have nt := mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) ht.1.le
  have x := g (A n) _ k nt
  have y := (transfer44_scalar p (a n) (s n) (A n) d h.1 k nt).trans_lt w
  exact (size44_compare _ _).trans_lt ((add_lt_add x y).trans_eq (add_halves e))

end
end SlabHeat3D.EulerSum
