import SlabHeat3D.Mixed44Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M

def rootShifts44 (P : SpatialPolynomial) : Shifts44 :=
  ⟨P.Index,P.finite,fun i => ((P.terms i).normal,(P.terms i).first,(P.terms i).second),
    fun i => if (P.terms i).output=false ∧ (P.terms i).input=false then (P.terms i).coeff 0 else 0⟩

theorem root44_board (P : SpatialPolynomial) :
    (fun i j : S => P.matrix (.inl i) (.inl j))=(rootShifts44 P).board := by
  funext i j
  rw [Shifts44.board,Matrix.sum_apply]
  apply sum_congr rfl
  intro x _
  simp only [modeMatrix,packetMomentum,packetSite,P.fixed]
  cases h : (P.terms x).output <;> cases g : (P.terms x).input <;>
    simp [rootShifts44,shiftEntry44,energyIndex,modeStep,wrapStep,h,g]

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "vol" => fun n => slabVolume n (m n)
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

/-- (51) for the actual root. The comparison to the bare periodic
chart includes the open faces before the position block is taken. -/
theorem mixed44_root {d : ℝ} (hd : 0<d) :
    ∃ Q : Shifts44,∀ᶠ n in atTop,
      RowHSApprox (vol n) (complexStiffness (W n)) Q.board (forwardCost ν 1+2) d := by
  have k := zero_le_one.trans (forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1))
  let t := min 1 (d/8)
  have h : 0<t := by unfold t; positivity
  obtain ⟨_,P,_,b⟩ := spatial_inputs p 0 h
  refine ⟨rootShifts44 P,?_⟩
  filter_upwards [(physical_chart_limit p a s scale m).eventually_lt_const (half_pos hd)] with n e
  have u : RowHSApprox (vol n) (complexChart (bareRoot ν n (m n))) P.matrix
      (forwardCost ν 1+2) (Real.sqrt 2*(2*t)) :=
    shift_grid_rows k (matrix_pair_of_action (bare_chart_action p)) h.le (min_le_left _ _) P
      (spatial_grid_error _ _ (bare_chart_multiplier p) P h.le b)
  rw [←root44_board]
  apply mixed44_corner (A:=complexChart (W n))
  refine ⟨u.pos,?_,u.second,?_⟩
  · have r := row_frame_of_pair k (matrix_pair_of_action
      (hartree_chart_action (n:=n) (M:=m n) p (a n) (s n)))
    exact fun z => (r z).trans (mul_le_mul_of_nonneg_right (by linarith) (coeff_nonneg _))
  · have r := u.gap
    rw [short_square_gap] at r ⊢
    have v : Real.sqrt 2≤2 := by norm_num [Real.sqrt_le_iff]
    have w : t≤d/8 := min_le_right _ _
    exact (hs_distance_triangle _ _ _).trans
      ((add_le_add e.le r).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr v) h.le]))

end
end SlabHeat3D.EulerSum
