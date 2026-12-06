import SlabHeat3D.Marks215Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}

def outer215 (B : Mat) (D : G) (h u C : ℝ) : Prop :=
  ∀ {j l : ℕ} (e : MarkLayout j l) (x : ComplexSlots J j) {H : ℝ},0≤H →
    (∀ τ b,cLength (read193 τ B u e b x)≤H) → ∀ σ c,
    cLength (marked215 B D h σ c e x)≤C*H

theorem outer215.full {B : Mat} {D : G} {h u C : ℝ} (g : outer215 B D h u C)
    (e : MarkLayout k d) (x : X) {H : ℝ} (hp : 0≤H)
    (q : ∀ τ b,cLength (read193 τ B u e b x)≤H) (σ : Sh) (c : C₂) :
    cLength (read193 σ B h e c (tensor214 D x))≤‖D‖^d*(C*H) :=
  (transfer215 D B h σ c e x).trans
    (mul_le_mul_of_nonneg_left (g e x hp q σ c) (by positivity))

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "O" => fun t : ℝ => NormedSpace.exp ((ε^2*t) • F)

open private exp_op215 from SlabHeat3D.Birth215Flow

/-- A common cost for the two marked rows, chosen before board size.
On a new mark only the extra factor is moved. On two old marks the
entire flow is moved, leaving the earlier input at time t+h. -/
theorem outside_cost215 {ν : ℝ} (p : 0<ν) (P Q : RealPoly211) (B : ℝ) :
    ∃ Z : ℝ,0≤Z ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
      let H := hartreeEnergyRoot n M p zero_le_one a s
      let D := board211 P Q (energyDriftMatrix H)ᵀ
      ∀ t : ℝ,0≤t → ε^2*t≤B → ∀ h : ℝ,
        outer215 H (NormedSpace.exp ((ε^2*t) • D)) h h Z ∧
        outer215 H (NormedSpace.exp (t • drift214 H ε P Q)) h (t+h) Z := by
  obtain ⟨_,_,w,wp,ws,g⟩ := physical215 p P Q B
  refine ⟨(2*(∑' u,w u))^2,sq_nonneg _,?_⟩
  intro n M _ ε a s H D t ht b h
  have u := ((g n M a s).2 t ht b).1
  constructor
  · intro j l e x r rp q σ c
    exact marked_bound215 H _ _ h h (read_expand215 p a s _
      (((board_comm214 p a s P Q).smul_right (ε^2*t)).exp_right) h) w wp ws u σ c e x rp q
  · intro j l e x r rp q σ c
    exact marked_bound215 H _ _ h (t+h) (dressed_read215 p a s P Q t h) w wp ws u σ c e x rp q

theorem outside_flow215 (t : ℝ) : U t=O t*propMatrix192 W t := by
  dsimp only
  rw [split214 p a s,propMatrix192,coefficient_exp192]
  exact ((((board_comm214 p a s P Q).smul_right (ε^2*t)).smul_left t).exp_right.exp_left).eq

theorem outside_norm215 {t B : ℝ} (ht : 0≤t) (b : ε^2*t≤B) :
    ‖O t‖≤Real.exp (B*‖F‖) := by
  refine (exp_op215 ((ε^2*t) • F)).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) ht)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right b (norm_nonneg _))

end
end SlabHeat3D.EulerSum
