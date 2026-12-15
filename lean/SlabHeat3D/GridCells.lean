import SlabHeat3D.TransverseTranslation
import SlabHeat3D.LocalCoefficient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # M3: grid cells on the wave circle

Paper (proofs of Lemma le:return-positive and of (stable)): the
compressions on the periodic grid are "Riemann sums of a continuous
kernel", compared with `𝒜` and with `span{1,Ω⁻¹}` in the limit. The
comparison uses the cells of the grid: the cell index of an angle, the
fact that the cells carry equal mass, and that each angle lies within
`2π/N` of the grid point of its cell.
-/

namespace SlabHeat3D
open MeasureTheory Set Real PacketTopology
noncomputable section

/-- The lift of an angle to `[0,2π)`. -/
def angleLift (θ : WaveCircle) : ℝ := (AddCircle.equivIco (2*π) 0 θ : ℝ)

theorem angleLift_mem (θ : WaveCircle) : angleLift θ ∈ Ico 0 (2*π) := by
  have := (AddCircle.equivIco (2*π) 0 θ).2; simpa using this

theorem angleLift_coe (θ : WaveCircle) : ((angleLift θ : ℝ) : WaveCircle)=θ :=
  (AddCircle.equivIco (2*π) 0).symm_apply_apply θ

theorem angleLift_of_mem {x : ℝ} (hx : x ∈ Ico 0 (2*π)) : angleLift (x : WaveCircle)=x := by
  unfold angleLift
  rw [AddCircle.equivIco_coe_eq (by simpa using hx)]

theorem angleLift_measurable : Measurable angleLift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2*π) 0).measurable

/-- The cell number of a lifted angle. -/
def cellNat (N : ℕ) (x : ℝ) : ℕ := ⌊N*x/(2*π)⌋₊

theorem cellNat_lt {N : ℕ} (hN : 0<N) {x : ℝ} (hx : x ∈ Ico 0 (2*π)) : cellNat N x<N := by
  unfold cellNat
  rw [Nat.floor_lt (by have := hx.1; positivity)]
  rw [div_lt_iff₀ (by positivity)]
  have : (0:ℝ)<N := by exact_mod_cast hN
  nlinarith [hx.2]

theorem cellNat_eq {N : ℕ} (hN : 0<N) {m : ℕ} {x : ℝ}
    (hx : x ∈ Ico (2*π*m/N) (2*π*(m+1)/N)) : cellNat N x=m := by
  have N0 : (0:ℝ)<N := by exact_mod_cast hN
  have p0 := pi_pos
  unfold cellNat
  obtain ⟨h1,h2⟩ := hx
  have x0 : 0 ≤ x := le_trans (by positivity) h1
  rw [Nat.floor_eq_iff (by positivity)]
  rw [div_le_iff₀ N0] at h1
  rw [lt_div_iff₀ N0] at h2
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem cellNat_measurable (N : ℕ) : Measurable (cellNat N) :=
  Nat.measurable_floor.comp ((measurable_const.mul measurable_id).div_const _)

/-- **The cell of an angle.** -/
def cellIdx (N : ℕ) (θ : WaveCircle) : ZMod N := (cellNat N (angleLift θ) : ZMod N)

theorem cellIdx_measurable (N : ℕ) : Measurable (cellIdx N) :=
  measurable_from_nat.comp ((cellNat_measurable N).comp angleLift_measurable)

theorem dist_coe_le (a b : ℝ) : dist (a : WaveCircle) (b : WaveCircle) ≤ |a-b| := by
  rw [dist_eq_norm,←AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- **Each angle is within `2π/N` of the grid point of its cell.** -/
theorem dist_cellIdx_le {N : ℕ} [NeZero N] (θ : WaveCircle) :
    dist θ (gridAngle (cellIdx N θ)) ≤ 2*π/N := by
  have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have N0 : (0:ℝ)<N := by exact_mod_cast hN
  have p0 := pi_pos
  set x := angleLift θ
  have hx := angleLift_mem θ
  set m := cellNat N x
  have hm : m<N := cellNat_lt hN hx
  have val : (cellIdx N θ).val=m := by
    simp only [cellIdx]; exact ZMod.val_cast_of_lt hm
  have fl := Nat.floor_le (show 0 ≤ N*x/(2*π) by have := hx.1; positivity)
  have fl' := Nat.lt_floor_add_one (N*x/(2*π))
  rw [gridAngle,val,unitAngle,←angleLift_coe θ]
  refine (dist_coe_le _ _).trans ?_
  rw [abs_le]
  have e1 : (m:ℝ) ≤ N*x/(2*π) := fl
  have e2 : N*x/(2*π)<m+1 := fl'
  rw [le_div_iff₀ (by positivity)] at e1
  rw [div_lt_iff₀ (by positivity)] at e2
  have a1 : x*N ≤ 2*π*m+2*π := by nlinarith
  have a2 : 2*π*m ≤ x*N := by nlinarith
  constructor
  · have : x-2*π*((m:ℝ)/N)=(x*N-2*π*m)/N := by field_simp
    rw [this,le_div_iff₀ N0]
    have : 2*π/N*N=2*π := by field_simp
    linarith
  · have : x-2*π*((m:ℝ)/N)=(x*N-2*π*m)/N := by field_simp
    rw [this]; gcongr; linarith

theorem zmod_sum_range {E : Type*} [AddCommMonoid E] {N : ℕ} [NeZero N] (g : ZMod N → E) :
    ∑ j : ZMod N,g j=∑ m ∈ Finset.range N,g (m : ZMod N) := by
  refine Finset.sum_bij' (fun j _ => j.val) (fun m _ => (m : ZMod N)) (fun j _ => ?_)
    (fun m _ => Finset.mem_univ _) (fun j _ => ZMod.natCast_zmod_val j) (fun m hm => ?_) (fun j _ => ?_)
  · exact Finset.mem_range.2 (ZMod.val_lt j)
  · exact ZMod.val_cast_of_lt (Finset.mem_range.1 hm)
  · rw [ZMod.natCast_zmod_val]

/-- **Equal cells**: `∫ g(cell θ) dθ = N⁻¹∑_j g(j)`. -/
theorem integral_cellIdx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} [NeZero N] (g : ZMod N → E) :
    ∫ θ,g (cellIdx N θ) ∂waveHaar=(N:ℝ)⁻¹ • ∑ j : ZMod N,g j := by
  have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have N0 : (0:ℝ)<N := by exact_mod_cast hN
  have p0 := pi_pos
  rw [waveHaar,AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*π) 0]
  set a : ℕ → ℝ := fun k => 2*π*k/N
  have a0 : a 0=0 := by simp [a]
  have aN : a N=0+2*π := by simp only [a]; field_simp; ring
  have aeq (m : ℕ) (hm : m<N) : ∀ᵐ x ∂(volume : Measure ℝ),x ∈ Set.uIoc (a m) (a (m+1)) →
      g (cellIdx N (x : WaveCircle))=g (m : ZMod N) := by
    have ne : ∀ᵐ x ∂(volume : Measure ℝ),x ≠ a (m+1) := by
      rw [ae_iff]; simp
    filter_upwards [ne] with x hx hI
    have am : a m ≤ a (m+1) := by
      simp only [a]; push_cast; gcongr; linarith
    rw [uIoc_of_le am] at hI
    have h1 : 2*π*m/N<x := by simpa [a] using hI.1
    have h2 : x ≤ 2*π*(m+1)/N := by simpa [a] using hI.2
    have h3 : x ≠ 2*π*(m+1)/N := by simpa [a] using hx
    have hIco : x ∈ Ico (2*π*m/N) (2*π*(m+1)/N) := ⟨h1.le,lt_of_le_of_ne h2 h3⟩
    have in02 : x ∈ Ico 0 (2*π) := by
      refine ⟨le_trans (by positivity) hIco.1,lt_of_lt_of_le hIco.2 ?_⟩
      rw [div_le_iff₀ N0]
      have : (m:ℝ)+1 ≤ N := by exact_mod_cast hm
      nlinarith
    simp only [cellIdx,angleLift_of_mem in02,cellNat_eq hN hIco]
  have piece (m : ℕ) (hm : m<N) :
      ∫ x in a m..a (m+1),g (cellIdx N (x : WaveCircle))=(a (m+1)-a m) • g (m : ZMod N) := by
    rw [←intervalIntegral.integral_const]
    exact intervalIntegral.integral_congr_ae (aeq m hm)
  have int (m : ℕ) (hm : m<N) : IntervalIntegrable (fun x : ℝ => g (cellIdx N (x : WaveCircle)))
      volume (a m) (a (m+1)) := by
    refine (intervalIntegrable_const (c:=g (m : ZMod N))).congr_ae ?_
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [aeq m hm] with x h hx using (h hx).symm
  have split := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) int
  rw [a0,aN] at split
  rw [←split,Finset.sum_congr rfl fun m hm => piece m (Finset.mem_range.1 hm),zmod_sum_range,
    Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_smul,show a (m+1)-a m=2*π/N by simp only [a]; push_cast; field_simp; ring]
  congr 1; field_simp

/-- The three-dimensional grid of cells. -/
abbrev CellGrid (N₁ N₂ N₃ : ℕ) := ZMod N₁ × ZMod N₂ × ZMod N₃

/-- **The cell of a wave vector.** -/
def cellIdx3 (N₁ N₂ N₃ : ℕ) (w : SlabWave) : CellGrid N₁ N₂ N₃ :=
  (cellIdx N₁ w.1,cellIdx N₂ w.2.1,cellIdx N₃ w.2.2)

theorem cellIdx3_measurable (N₁ N₂ N₃ : ℕ) : Measurable (cellIdx3 N₁ N₂ N₃) :=
  ((cellIdx_measurable N₁).comp measurable_fst).prodMk
    (((cellIdx_measurable N₂).comp (measurable_fst.comp measurable_snd)).prodMk
      ((cellIdx_measurable N₃).comp (measurable_snd.comp measurable_snd)))

theorem cell_integrable {E : Type*} [NormedAddCommGroup E] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {c : α → G} (hc : Measurable c) (g : G → E) :
    Integrable (fun x => g (c x)) μ := by
  refine Integrable.of_bound (C:=∑ j,‖g j‖) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((StronglyMeasurable.of_discrete (f:=g)).comp_measurable hc).aestronglyMeasurable
  · exact Finset.single_le_sum (f:=fun j => ‖g j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ _)

/-- **Equal cells in three dimensions.** -/
theorem integral_cellIdx3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃] (g : CellGrid N₁ N₂ N₃ → E) :
    ∫ w,g (cellIdx3 N₁ N₂ N₃ w) ∂waveLaw=((N₁*N₂*N₃:ℕ):ℝ)⁻¹ • ∑ j,g j := by
  rw [waveLaw,integral_prod _ (cell_integrable (cellIdx3_measurable _ _ _) g)]
  have inner (θ : WaveCircle) : ∫ v,g (cellIdx3 N₁ N₂ N₃ (θ,v)) ∂(waveHaar.prod waveHaar)=
      (N₂:ℝ)⁻¹ • ∑ j₂ : ZMod N₂,(N₃:ℝ)⁻¹ • ∑ j₃ : ZMod N₃,g (cellIdx N₁ θ,j₂,j₃) := by
    have hint : Integrable (fun v : WaveCircle × WaveCircle => g (cellIdx N₁ θ,cellIdx N₂ v.1,cellIdx N₃ v.2))
        (waveHaar.prod waveHaar) :=
      cell_integrable (((cellIdx_measurable N₂).comp measurable_fst).prodMk
        ((cellIdx_measurable N₃).comp measurable_snd)) (fun j : ZMod N₂ × ZMod N₃ => g (cellIdx N₁ θ,j))
    rw [show (fun v : WaveCircle × WaveCircle => g (cellIdx3 N₁ N₂ N₃ (θ,v)))=
        fun v => g (cellIdx N₁ θ,cellIdx N₂ v.1,cellIdx N₃ v.2) from rfl,integral_prod _ hint]
    have i3 (x : WaveCircle) : ∫ y,g (cellIdx N₁ θ,cellIdx N₂ x,cellIdx N₃ y) ∂waveHaar=
        (N₃:ℝ)⁻¹ • ∑ j₃ : ZMod N₃,g (cellIdx N₁ θ,cellIdx N₂ x,j₃) :=
      integral_cellIdx (fun j₃ : ZMod N₃ => g (cellIdx N₁ θ,cellIdx N₂ x,j₃))
    simp only [i3]
    exact integral_cellIdx (fun j₂ : ZMod N₂ => (N₃:ℝ)⁻¹ • ∑ j₃ : ZMod N₃,g (cellIdx N₁ θ,j₂,j₃))
  simp only [inner]
  rw [integral_cellIdx (fun j₁ : ZMod N₁ => (N₂:ℝ)⁻¹ • ∑ j₂ : ZMod N₂,(N₃:ℝ)⁻¹ • ∑ j₃ : ZMod N₃,g (j₁,j₂,j₃))]
  simp only [Fintype.sum_prod_type,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1; push_cast; field_simp

/-- The grid point of a cell. -/
def cellPoint3 {N₁ N₂ N₃ : ℕ} (j : CellGrid N₁ N₂ N₃) : SlabWave :=
  (gridAngle j.1,gridAngle j.2.1,gridAngle j.2.2)

/-- **Each wave vector lies near the grid point of its cell.** -/
theorem dist_cellIdx3_le {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃] (w : SlabWave) :
    dist w (cellPoint3 (cellIdx3 N₁ N₂ N₃ w)) ≤ 2*π/N₁+2*π/N₂+2*π/N₃ := by
  have a := dist_cellIdx_le (N:=N₁) w.1
  have b := dist_cellIdx_le (N:=N₂) w.2.1
  have c := dist_cellIdx_le (N:=N₃) w.2.2
  have p0 := pi_pos
  have h1 : 0 ≤ 2*π/N₁ := by positivity
  have h2 : 0 ≤ 2*π/N₂ := by positivity
  have h3 : 0 ≤ 2*π/N₃ := by positivity
  simp only [cellPoint3,cellIdx3,Prod.dist_eq,max_le_iff]
  exact ⟨by linarith,by linarith,by linarith⟩

end
end SlabHeat3D
