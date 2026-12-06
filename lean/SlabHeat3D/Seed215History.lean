import SlabHeat3D.Marks215Tower
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open PacketTopology Fin.CommRing
variable {n M : ℕ} [NeZero M] {ν ε B C : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "R₀" => growingWindows B n
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)

/-- R22 (193) in the time budget of R24. Only the last weight changes.
All predecessors retain the original windows and paper weights. -/
theorem path_marks215 (hn : 0<n) (hb : 0<B) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((2*B+1)*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) (x : ComplexSlots J 2) (j : ℕ) (t : Path191 (j+1))
    {w : ℝ → ℂ} (hw : MemLp w 2 (volume.restrict (Icc 0 (R₀ j))))
    (unit : ∀ᵐ u ∂volume.restrict (Icc 0 (R₀ j)),‖w u‖≤1)
    (h : ℝ) (hp : 0≤h) (win : elapsed193 B n (j+1)+h≤(2*B+1)*n) :
    reads215 U h (z • layerIntegral U (R₀ j) w (u191 U B ξ x j t))
      (cost193 ν C B (j+1)*layerSize x*delay193 h) := by
  induction j using Nat.strong_induction_on generalizing h w with
  | h j ih =>
    intro d e σ c
    have card := Fintype.card_congr e
    simp only [Fintype.card_sum,Fintype.card_fin] at card
    have eq : d=layerPred j+1 := by omega
    subst d
    let path : Path191 j × Fin (layerPred j+1) := t
    let y := v191 U B ξ x j path.1
    have r := window193 hb hn j ξ
    rw [elapsed193_succ] at win
    have wh : R₀ j+h≤(2*B+1)*n := by linarith [r.2.1]
    have v := step193 p zero_le_one a s σ hn r.1 hp wh hc decay hw unit y path.2 e c
    have ap := layer_size_nonneg x
    have tp : 0≤threeCost ν C := Real.sqrt_nonneg _
    have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
    have cp := cost193_nonneg hc ν B j
    have dp := delay193_pos hp
    rw [cost193]
    by_cases hit : touchesNew e
    · have lim := mul_le_mul_of_nonneg_right (show B+1≤2*B+1 by linarith) (Nat.cast_nonneg (α:=ℝ) n)
      have sz := v191_bound p a s hn hb hc.le (fun u hu => decay u ⟨hu.1,hu.2.trans lim⟩) ξ x j path.1
      refine (v.1 hit).trans ((mul_le_mul (delay193_integral r.1.le hp)
        (mul_le_mul_of_nonneg_left sz fp.le)
        (mul_nonneg fp.le (layer_size_nonneg y)) (by positivity)).trans ?_)
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg tp cp)) ap) dp.le)
      exact le_of_eq (by ring)
    obtain ⟨f,b⟩ := v.2 hit
    cases j with
    | zero =>
      have q := Fintype.card_congr f
      simp [layerPred] at q
    | succ m =>
      have cf : Continuous (fun u => size193 σ U (u+h) f c y) :=
        (size193_cont σ U f c y).comp (continuous_id.add continuous_const)
      have prev := square193 hn r.1.le (r.2.2.1 (Nat.succ_pos m)) (mul_nonneg cp ap) hp cf
        (fun _ => div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _))
        (fun u hu => ih m (Nat.lt_succ_self _) path.1
          (paper_weight_mem (R:=R₀) ξ (memLp_const (1:ℂ)) m) (window193 hb hn m ξ).2.2.2
          (u+h) (add_nonneg hu.1 hp) (by linarith [hu.2]) f σ c)
      refine b.trans ((mul_le_mul_of_nonneg_left prev.1 tp).trans ?_)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
          (by positivity : 0≤13*freshCost ν 1 C*(threeCost ν C*Real.sqrt (B+1))^(m+1))
          (a:=threeCost ν C*cost193 ν C B (m+1))) ap) dp.le

end
end SlabHeat3D.EulerSum
