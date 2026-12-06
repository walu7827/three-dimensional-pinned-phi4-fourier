import SlabHeat3D.Poly211Open
import SlabHeat3D.Polar207Pair
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
open scoped SchwartzMap FourierTransform
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))
variable {B : ℝ}

include scale in
/-- Fix the polynomial first. Its open and periodic evaluations differ
by o(1) on each marked leg of (201), by the same comparison as (205). -/
theorem transfer211 (P Q : RealPoly211) (η b : ℝ) {δ : ℝ} (h : 0<δ) :
    ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (k : ℕ) (i : Fin (k+1))
      (x : ComplexSlots (J n) (k+1)),tensorEstimate201 (W n s) η x b →
        layerSize (leg194 (board211 P Q (energyDriftMatrix (W n s))ᵀ-
          board211 P Q (bareSpin ν)ᵀ) i x)<δ := by
  filter_upwards [transfer205 (m:=m) p a scale (board_approx211 P Q) η b h] with n t
  exact fun s => t s 0 ⟨le_rfl,le_rfl⟩

include scale in
/-- Choose the polynomial before the fixed clock frequency. The
estimate pays for the sum over all legs and the true Gibbs source.
The size threshold may depend on η. -/
theorem replace211 (hb : 0<B) (k : ℕ) {b L δ : ℝ} (lp : 0≤L) (h : 0<δ) :
    ∃ P Q : RealPoly211,
      (∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
        ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ) ∧
      ∀ η : ℝ,∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (x : ComplexSlots (J n) (k+1)),
        tensorEstimate201 (W n s) η x b →
        dualEstimate201 (n:=n) (M:=m n) p (a n) s B η k L →
        let Y := slots203 x (D206 ν)
        let Z := slots203 x (board211 P Q (energyDriftMatrix (W n s))ᵀ)
        layerSize (Y-Z)<δ ∧
        ‖bracket196 p (a n) s B η Y-bracket196 p (a n) s B η Z‖<δ := by
  let f := fun r : ℝ => ((k+1:ℕ):ℝ)*(r*b+r)
  have c : Continuous f := by unfold f; fun_prop
  have z : f 0=0 := by simp [f]
  obtain ⟨r,rp,d,t,u⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin).and
    (((gt_mem_nhds h).filter_mono nhdsWithin_le_nhds).and
      (((c.continuousAt.eventually (gt_mem_nhds (show f 0<δ by simpa [z] using h))).filter_mono
        nhdsWithin_le_nhds).and (((continuous_const.mul c :
          Continuous (fun r => L*f r)).continuousAt.eventually
            (gt_mem_nhds (show L*f 0<δ by simpa [z] using h))).filter_mono
              nhdsWithin_le_nhds)))).exists
  change 0<r at rp
  obtain ⟨P,Q,g⟩ := periodic_approx211 p rp
  refine ⟨P,Q,fun n M _ => (g n M).trans d.le,fun η => ?_⟩
  filter_upwards [transfer211 (m:=m) p a scale P Q η b rp,eventually_gt_atTop 0] with n v hn
  intro s x hx hy
  let A := board211 P Q (energyDriftMatrix (W n s))ᵀ
  let T := board211 P Q ((bareSpin ν : Matrix (J n) (J n) ℝ)ᵀ)
  have e (i : Fin (k+1)) : layerSize (leg194 (D206 ν-A) i x)≤r*b+r := by
    rw [show D206 ν-A=(D206 ν-T)-(A-T) by abel,leg_diff207]
    exact (sub201 _ _).trans (add_le_add ((leg_size202 _ _ _).trans
      (mul_le_mul (g n (m n)) hx.1 (layer_size_nonneg _) rp.le)) (v s k i x hx).le)
  have m₀ : layerSize (slots203 x (D206 ν)-slots203 x A)≤f r := by
    rw [←map_sub]
    change layerSize (∑ i,leg194 (D206 ν-A) i x)≤_
    refine (sum_size198 _).trans ?_
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul,f] using
      sum_le_card_nsmul univ _ _ (fun i _ => e i)
  refine ⟨m₀.trans_lt t,?_⟩
  dsimp only
  rw [bracket_grade207 p (a n) s hn hb.le,bracket_grade207 p (a n) s hn hb.le,
    ←map_sub,←bracket_grade207 p (a n) s hn hb.le]
  exact (hy _).1.trans_lt ((mul_le_mul_of_nonneg_left m₀ lp).trans_lt u)

end
end SlabHeat3D.EulerSum
