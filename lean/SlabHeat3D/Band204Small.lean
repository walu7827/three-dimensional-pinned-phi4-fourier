import SlabHeat3D.Band204Loss
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {ν η b : ℝ}

/-- Package the varying board, tensor and marked slot only to take the
uniform limit in n. Membership requires the actual two estimates (201). -/
structure Board204 (ν η b : ℝ) where
  n : ℕ
  M : ℕ
  nz : NeZero M
  ε : ℝ
  p : 0<ν
  a : 0≤ε
  s : 3*ε<ν^4
  k : ℕ
  h : Fin (k+1)
  x : ComplexSlots (SlabCoord (Site n M)) (k+1)
  hx : letI := nz
       tensorEstimate201 (hartreeEnergyRoot n M p zero_le_one a s) η x b

attribute [instance] Board204.nz
set_option quotPrecheck false

local notation "W" => Board204 ν η b
local notation "L" => comap (fun u : W => u.n) atTop
local notation "Z" => (u : W) → Matrix (SlabCoord (Site u.n u.M)) (SlabCoord (Site u.n u.M)) ℝ

def Small204 (A : Z) : Prop :=
  Tendsto (fun u : W => layerSize (leg194 (A u) u.h u.x)) L (𝓝 0)

theorem small_iff204 (A : Z) : Small204 A ↔
    ∀ δ : ℝ,0<δ → ∀ᶠ u in L,layerSize (leg194 (A u) u.h u.x)<δ := by
  rw [Small204,Metric.tendsto_nhds]
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (layer_size_nonneg _)]

theorem Small204.eq {A B : Z} (h : Small204 A) (e : ∀ᶠ u in L,A u=B u) : Small204 B :=
  Tendsto.congr' (e.mono fun _ w => by rw [w]) h

theorem Small204.add {A B : Z} (h : Small204 A) (g : Small204 B) :
    Small204 (fun u => A u+B u) := by
  rw [small_iff204] at h g ⊢
  intro δ d
  filter_upwards [h _ (half_pos d),g _ (half_pos d)] with u v w
  have q := (mark204 u.h u.x).map_add (A u) (B u)
  change leg194 _ _ _=leg194 _ _ _+leg194 _ _ _ at q
  rw [q]
  exact (add_size202 _ _).trans_lt (by linarith)

theorem Small204.sub {A B : Z} (h : Small204 A) (g : Small204 B) :
    Small204 (fun u => A u-B u) := by
  rw [small_iff204] at h g ⊢
  intro δ d
  filter_upwards [h _ (half_pos d),g _ (half_pos d)] with u v w
  have q := (mark204 u.h u.x).map_sub (A u) (B u)
  change leg194 _ _ _=leg194 _ _ _-leg194 _ _ _ at q
  rw [q]
  exact (sub201 _ _).trans_lt (by linarith)

theorem Small204.left {A : Z} (h : Small204 A) (B : Z) (c : ℝ)
    (e : ∀ u,‖B u‖≤c) : Small204 (fun u => B u*A u) := by
  unfold Small204 at *
  have q := h.const_mul c
  rw [mul_zero] at q
  refine squeeze_zero (fun _ => layer_size_nonneg _) (fun u => ?_) q
  rw [compose203]
  exact (leg_size202 ..).trans (mul_le_mul_of_nonneg_right (e u) (layer_size_nonneg _))

end
end SlabHeat3D.EulerSum
