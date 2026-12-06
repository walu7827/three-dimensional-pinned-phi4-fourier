import SlabHeat3D.Return44Seam
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Vol" => slabVolume n M
local notation "R₀" => S → J → ℂ

def cut44 (r : ℕ) (A : R₀) (i : S) (j : J) := if interior44 r i then A i j else 0

theorem cut44_frame {K : ℝ} {A : R₀} (h : ReturnFrame A K) (r : ℕ) :
    ReturnFrame (cut44 r A) K := by
  intro z
  refine le_trans ?_ (h z)
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  by_cases a : interior44 r i
  · simp [cut44,a]
  · simp [cut44,a]

/-- Squared normalized HS cost of removing base rows, including all
three seams. The operator bound does not change. -/
theorem cut44_gap {K : ℝ} {A : R₀} (p : 0≤K) (h : ReturnFrame A K) (r : ℕ) :
    rowGap Vol A (cut44 r A)≤Real.sqrt (fraction44 r n M*K^2) := by
  have pos : 0<Vol := slab_volume_pos
  have g : rowHS (A-cut44 r A)^2≤Vol*fraction44 r n M*K^2 := by
    rw [row_hs_sq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (seam44_count r) (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases a : interior44 r i
    · simp [cut44,a]
    · have b := pow_le_pow_left₀ (coeff_nonneg _) (return_frame_column (return_frame_flip p h) i) 2
      simpa [cut44,a,c_length_sq,cMass] using b
  apply (Real.le_sqrt (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (row_hs_nonneg _))
    (by unfold fraction44; positivity)).mpr
  rw [mul_pow,inv_pow,Real.sq_sqrt pos.le,inv_mul_le_iff₀ pos,←mul_assoc]
  exact g

omit [∀ n,NeZero (m n)] in
theorem cut44_small (hm : Tendsto m atTop atTop) (r : ℕ) (K : ℝ) {d : ℝ} (hd : 0<d) :
    ∀ᶠ n in atTop,Real.sqrt (fraction44 r n (m n)*K^2)<d := by
  have a : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (le_add_of_nonneg_right zero_le_one : (n:ℝ)≤n+1)) tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have t := (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop a).add
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop b)).const_mul (2*r:ℝ)
  have z : Tendsto (fun n => Real.sqrt (fraction44 r n (m n)*K^2)) atTop (𝓝 0) := by
    simpa only [fraction44,zero_add,mul_zero,zero_mul,Real.sqrt_zero] using (t.mul_const (K^2)).sqrt
  exact z.eventually_lt_const hd

theorem cut44_approx {K d : ℝ} {A B : R₀} (h : RowHSApprox Vol A B K (d/2))
    (r : ℕ) (u : Real.sqrt (fraction44 r n M*K^2)<d/2) :
    RowHSApprox Vol A (cut44 r B) K d := by
  refine ⟨h.pos,h.first,cut44_frame h.second r,?_⟩
  have g := (cut44_gap h.pos h.second r).trans u.le
  have e := mul_le_mul_of_nonneg_left (row_hs_add (A-B) (B-cut44 r B))
    (show 0≤(Real.sqrt Vol)⁻¹ by positivity)
  rw [sub_add_sub_cancel,mul_add] at e
  exact e.trans ((add_le_add h.gap g).trans_eq (add_halves d))

end
end SlabHeat3D.EulerSum
