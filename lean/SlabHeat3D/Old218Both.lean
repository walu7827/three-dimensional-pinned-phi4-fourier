import SlabHeat3D.Old218Square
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
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)
local notation "T" => ComplexSlots J (k+1)
local notation "N" => (n:ℝ)

/-- Both marks are old. Keep the full damped square integral until
after transferring the reading to time t in the preceding layer. -/
theorem both_old218 (hn : 0<n) {B b C Z L₀ Y₀ : ℝ} (hr : 0<R) (win : R≤N*B)
    (hc : 0<C) (bp : 0≤b) (zp : 0≤Z) (yp : 0≤Y₀) (op : ‖F‖≤L₀) (scale : ε^2*R≤b)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (outer : ∀ t ∈ Icc (0:ℝ) R,outer215 W (U t) 0 (t+0) Z)
    {w : ℝ → ℝ} (cw : Continuous w) (unit : ∀ t ∈ Icc (0:ℝ) R,|w t|≤1)
    {x : ℝ → T} (cx : Continuous x)
    (q : ∀ t ∈ Icc (0:ℝ) R,reads215 W t (x t) (Y₀*delay193 t))
    (e : MarkLayout (k+3) (k+1)) (old : ¬touchesNew e) (σ : Sh) (c : C₂) :
    size193 σ W 0 e c (∫ t,w t • tensor214 (U t) (rawRise W⁻¹ (x t)) ∂μ)≤
      Real.exp (b*L₀)^(k+1)*Z*threeCost ν C*Real.sqrt (Y₀^2*mean217 B n) := by
  obtain ⟨u,eq⟩ := match_old_layout e old
  have card := Fintype.card_congr u
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  have sn : 0<Real.sqrt n := by positivity
  have cd : ContinuousOn delay193 (Icc (0:ℝ) R) := by
    simpa using delay193_on (R:=R) (le_refl 0)
  have i : ContinuousOn (fun t => (w t*(Y₀*delay193 t/Real.sqrt n))^2) (Icc (0:ℝ) R) :=
    (cw.continuousOn.mul ((continuousOn_const.mul cd).div_const (Real.sqrt n))).pow 2
  rw [size193,same_marks_length193 σ W 0 _ _ _ eq]
  have v := old_time215 p a s P Q hr hc.le bp zp scale decay outer σ c u cw cx
    (H:=fun t => Y₀*delay193 t/Real.sqrt n)
    (fun t ht => div_nonneg (mul_nonneg yp (delay193_pos ht.1).le) sn.le)
    (i.integrableOn_compact isCompact_Icc) (fun t ht τ d => by
      rw [add_zero]
      exact (le_div_iff₀' sn).mpr (q t ht _ τ d))
  refine v.trans ?_
  rw [show k-2+3=k+1 by omega]
  have tp : 0≤threeCost ν C := Real.sqrt_nonneg _
  have le := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op bp)) (k+1)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le zp) tp)
    (Real.sqrt_le_sqrt (square_old218 hn win cw unit)) (Real.sqrt_nonneg _) (by positivity)

end
end SlabHeat3D.EulerSum
