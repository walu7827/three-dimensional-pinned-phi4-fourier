import SlabHeat3D.Invar201Dual
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "H" => harmonicAction U
variable {B : ℝ}

def tensorEstimate201 (A : Mat) (η : ℝ) (v : X) (b : ℝ) : Prop :=
  layerSize v≤b ∧ layerSize (harmonicAction A v)≤((Real.sqrt n)⁻¹+|η/n|)*b

def dualEstimate201 (B η : ℝ) (k : ℕ) (b : ℝ) : Prop :=
  ∀ x : ComplexSlots J (k+1),
    ‖bracket196 p a s B η x‖≤b*layerSize x ∧
    ‖bracket196 p a s B η (H x)‖≤((Real.sqrt n)⁻¹+|η/n|)*(b*layerSize x)

theorem pair_size201 {f : J → J → ℂ} {b : ℝ} (hb : 0≤b) (h : PairBound f b) :
    layerSize (halfSlots f)≤Real.sqrt 2*(b/2) := by
  have u := input_pair_scale h (1/2)
  rw [show ‖(1/2:ℂ)‖*b=b/2 by norm_num; ring] at u
  exact quadratic_matrix_size _ (by positivity) (input_row_mass (by positivity) u)

/-- Uniform short-time consequence immediately before (202).
The threshold is independent of the board, time and tensor satisfying (201). -/
theorem short201 (η b R : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop,∀ (M : ℕ) [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε)
      (s : 3*ε<ν^4) (k : ℕ) (v : ComplexSlots (SlabCoord (Site n M)) (k+1)),
      let A := hartreeEnergyRoot n M p zero_le_one a s
      tensorEstimate201 A η v b → ∀ t ∈ Icc (0:ℝ) R,
        layerSize (propagateSlots A t v-v)<δ := by
  have lim : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have q : Tendsto (fun n : ℕ => η/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((lim.inv_tendsto_atTop.add q.abs).mul_const b).const_mul R
  simp only [abs_zero,add_zero,zero_mul,mul_zero] at h
  filter_upwards [h.eventually_lt_const hd] with n u
  intro M _ ν ε p a s k v A e t ht
  exact lt_of_le_of_lt ((move201 p a s ht.1 v).trans
    (mul_le_mul ht.2 e.2 (layer_size_nonneg _) (ht.1.trans ht.2))) u

end
end SlabHeat3D.EulerSum
