import SlabHeat3D.FrequencyProjection
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)
local notation "S" => (fun n => Site n (m n))
local notation "J" => (fun n => SlabCoord (S n))
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "U" => (fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (he n) s)
local notation "C₀" => (fun n (s : 3*ε n<ν^4) => hartreeProfile n (m n) p zero_le_one (he n) s)

/-- R13 (115). Combine the already integrated quadratic-input error
with domination for the fourth-input difference. No uniform rate in
frequency is needed for the fixed-frequency limit. -/
theorem frequency_return_limit (hb : 0≤B) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (F : ∀ n,Matrix (S n) (S n) ℝ → ℝ → Matrix (J n) (J n) ℂ)
    {b : ℕ → ℝ → ℂ} (ib : FrequencyWeight b)
    {z : ℝ → H} (c : Continuous z) {R : ℝ} (r : ∀ η,‖z η‖≤R)
    (fixed : ∀ η,TrueFourthLimit p he B η (fun n V => F n V η) (z η) g)
    {D : ℝ} (d : 0≤D)
    (window : ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      (∀ i j,Measurable (fun η => F n (U n s) η i j)) ∧
      ∀ η,ReturnWindow (U n s) (F n (U n s) η) (B*n) D)
    (lower : ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let A := F n (U n s)
      let f := fourthSourceError (U n s) ν (ε n) B A (b n)
      (∀ η,IsHarmonicTwo (U n s)
        (duhamelForce (U n s) (C₀ n s) (B*n) (η/n) (fourthWick (U n s) (A η)))
        (fourthWick (U n s) (fullReturnHessian (U n s) (A η) (B*n) (η/n)))) ∧
      Integrable f ∧ (∫ η,‖f η‖)<δ) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      FrequencyProjection (U n s) (C₀ n s) ν (ε n) B (F n (U n s)) (b n) (wrappedWindow g n) z δ := by
  let l := fun n (s : 3*ε n<ν^4) => frequencyFourthRead (U n s) ν (ε n) B (F n (U n s))
  let v := fun n (s : 3*ε n<ν^4) => frequencyPacketRead (U n s) ν (ε n) B (wrappedWindow g n) z
  let K := returnTailCost ν B D 0
  let L := shortSourceCost ν B*(Real.sqrt 2*R)
  have w : ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,Measurable (l n s) ∧ Measurable (v n s) ∧
      (∀ η,‖l n s η‖≤K) ∧ (∀ η,‖v n s η‖≤L) := by
    filter_upwards [window,wrapped_unit g hg,eventually_gt_atTop 0] with n t u hn
    intro s
    exact frequency_board_bounds p (he n) s hn hb (t s).1 d (t s).2 u c r
  intro δ dp
  have q := lower _ (half_pos dp)
  have bound : ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      Measurable (fun η => l n s η+v n s η) ∧ ∀ η,‖l n s η+v n s η‖≤K+L := by
    filter_upwards [w,q] with n h j
    obtain ⟨s,_⟩ := j
    obtain ⟨a,b,t,u⟩ := h s
    exact ⟨s,a.add b,fun η => (norm_add_le _ _).trans (add_le_add (t η) (u η))⟩
  have t := frequency_domination (P:=fun n => 3*ε n<ν^4) ib
    (fun n s η => l n s η+v n s η) bound (fun η => fixed η) (half_pos dp)
  filter_upwards [w,q,t] with n h j y
  obtain ⟨s,a,i,k⟩ := j
  obtain ⟨_,y⟩ := y
  obtain ⟨m₁,m₂,b₁,b₂⟩ := h s
  refine ⟨s,?_⟩
  exact frequency_board_projection _ _ _ _ _ _ _ _ _ _ a i k
    (frequency_weighted_mem (ib.1 n) m₁ b₁) (frequency_weighted_mem (ib.1 n) m₂ b₂) y

end
end SlabHeat3D
