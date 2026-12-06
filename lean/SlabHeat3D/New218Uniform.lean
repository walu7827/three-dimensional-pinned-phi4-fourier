import SlabHeat3D.New218Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

variable {k : ℕ} {D₀ : ℝ}
local notation "Jₙ" => fun n => SlabCoord (Site n (m n))
local notation "Xₙ" => fun n => ComplexSlots (Jₙ n) (k+1)
local notation "Pm" => Equiv.Perm (Fin (k+3))
variable (P Q : RealPoly211) (σ : Equiv.Perm (Fin (k+3))) (e : LegPair (k+3))
    (hit : latest196 σ e)

local notation "A" => fun n s => drift214 (W n s) (ε n) P Q

include scale hd aspect hit in
/-- Uniformity over the physical choices follows by applying the same
(213) argument to any sequence selected from the bounded curves. -/
theorem ray_uniform218 (hb : 0<B) (dp : 0≤D₀) {d : ℝ} (damp : 0≤d)
    {δ : ℝ} (tol : 0<δ) :
    ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ x v : ℝ → Xₙ n,Curve218 B D₀ x v →
      ‖∫ t in Icc (0:ℝ) (B*n),read218 p (a n) s B (ray218 (W n s) (A n s) d σ e x t)‖≤δ := by
  classical
  let good := fun n (s : 3*ε n<ν^4) (x : ℝ → Xₙ n) =>
    ‖∫ t in Icc (0:ℝ) (B*n),read218 p (a n) s B (ray218 (W n s) (A n s) d σ e x t)‖≤δ
  have chooseOne (n : ℕ) (s : 3*ε n<ν^4) :
      ∃ x v : ℝ → Xₙ n,Curve218 B D₀ x v ∧
        (good n s x → ∀ y z,Curve218 B D₀ y z → good n s y) := by
    by_cases q : ∀ y z,Curve218 B D₀ y z → good n s y
    · refine ⟨fun _ => 0,fun _ => 0,⟨continuous_const,fun r => hasDerivAt_const r _,?_⟩,fun _ => q⟩
      intro r _
      simpa [layerSize,cLength,cMass] using dp
    · push Not at q
      obtain ⟨x,v,h,bad⟩ := q
      exact ⟨x,v,h,fun u => (bad u).elim⟩
  choose x v h j using chooseOne
  have z := (ray_limit218 p a scale hd aspect P Q σ e hit x v
    (Eventually.of_forall h) hb dp damp).norm
  rw [norm_zero] at z
  filter_upwards [z.eventually_le_const tol] with n q s
  rw [dif_pos s] at q
  exact j n s q

include scale hd aspect in
theorem all_rays218 (hb : 0<B) (dp : 0≤D₀) {d : ℝ} (damp : 0≤d)
    {δ : ℝ} (tol : 0<δ) :
    ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ x v : ℝ → Xₙ n,Curve218 B D₀ x v →
      ∀ (e : LegPair (k+3)) (σ : Pm),latest196 σ e →
      ‖∫ t in Icc (0:ℝ) (B*n),read218 p (a n) s B (ray218 (W n s) (A n s) d σ e x t)‖≤δ := by
  classical
  have q (e : LegPair (k+3)) (σ : Pm) :
      ∀ᶠ n in atTop,latest196 σ e → ∀ s : 3*ε n<ν^4,∀ x v : ℝ → Xₙ n,Curve218 B D₀ x v →
        ‖∫ t in Icc (0:ℝ) (B*n),read218 p (a n) s B (ray218 (W n s) (A n s) d σ e x t)‖≤δ := by
    by_cases u : latest196 σ e
    · exact (ray_uniform218 p a scale hd aspect P Q σ e u hb dp damp tol).mono fun _ j _ => j
    · exact Eventually.of_forall fun _ j => (u j).elim
  filter_upwards [Filter.eventually_all.mpr (fun e => Filter.eventually_all.mpr (q e))] with n j s x v h e σ u
  exact j e σ u s x v h

end
end SlabHeat3D.EulerSum
