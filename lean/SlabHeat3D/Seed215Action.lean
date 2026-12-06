import SlabHeat3D.Seed215Leg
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
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "V" => slabVolume n M
variable {R : ℝ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "T" => ComplexSlots J (k+1)

/-- Sum the actual one-leg actions defining the fixed same-degree input. -/
theorem slots_marks215 (hn : 0<n) (w : RelativeStep → ℝ) (wp : ∀ v,0≤w v) (ws : Summable w)
    (hw : ∀ b a i v,|weight215 (outside215 W F) b a i v|≤w v)
    {h D L₀ : ℝ} (op : ‖F‖≤L₀) (dp : 0≤D) (x : T) (q : reads215 W h x D) :
    reads215 W h (slots203 x F) (((k+1:ℕ):ℝ)*(max L₀ (2*∑' v,w v)*D)) := by
  have sn : 0<Real.sqrt n := by positivity
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  have one (i : Fin (k+1)) : reads215 W h (leg194 F i x) (max L₀ (2*∑' v,w v)*D) := by
    intro j e σ c
    rw [←le_div_iff₀' sn,size193,div_le_iff₀ vp,mul_div_assoc,mul_assoc]
    exact leg_marks215 p a s P Q w wp ws hw op (mul_nonneg (div_nonneg dp sn.le) vp.le) e x
      (fun τ b => (div_le_iff₀ vp).mp ((le_div_iff₀' sn).mpr (q e τ b))) i σ c
  intro j e σ c
  simpa only [Fintype.card_fin] using reads_sum215 hn (fun i => leg194 F i x) one e σ c

theorem start_read215 {l : ℕ} (B : Mat) {h D : ℝ}
    (x : ComplexSlots J (layerPred l+3)) (q : reads215 B h x D) :
    reads215 B h (start214 (l:=l) x) D := by
  have t {i j : ℕ} (a : i=j) (y : ComplexSlots J (i+2)) (v : reads215 B h y D) :
      reads215 B h (regrade214 a y) D := by subst j; exact v
  intro r e σ c
  exact t (layer_degree l) x q e σ c

end
end SlabHeat3D.EulerSum
