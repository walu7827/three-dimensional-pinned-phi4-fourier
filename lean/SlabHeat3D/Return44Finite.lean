import SlabHeat3D.Return44Difference
import SlabHeat3D.ShiftIntegralSymbol
import SlabHeat3D.FacePeriodicReturn
import SlabHeat3D.PhysicalQuantizedBound
import SlabHeat3D.SmoothBulkTail
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "Symb" => PacketPoint → Matrix Bool Bool ℂ
local notation "vol" => fun n => slabVolume n (m n)

/-- The norm bound is chosen before the tolerance. At each tolerance
the finite shifts are fixed before the board size tends to infinity. -/
def Finite44 (A : ∀ n,Sqₙ n) (K : ℝ) : Prop :=
  0≤K ∧ ∀ d : ℝ,0<d → ∃ (B : ∀ n,Sqₙ n) (f : Symb),HasBlocks B f ∧
    ∀ᶠ n in atTop,RowHSApprox (vol n) (A n) (B n) K d

theorem widen44 {X Y : Type*} [Fintype X] [Fintype Y] {V K L d e : ℝ}
    {A B : X → Y → ℂ} (a : RowHSApprox V A B K d) (k : K≤L) (h : d≤e) :
    RowHSApprox V A B L e :=
  ⟨a.pos.trans k,fun z => (a.first z).trans (mul_le_mul_of_nonneg_right k (coeff_nonneg _)),
    fun z => (a.second z).trans (mul_le_mul_of_nonneg_right k (coeff_nonneg _)),a.gap.trans h⟩

theorem Finite44.mul {A B : ∀ n,Sqₙ n} {K L : ℝ} (a : Finite44 A K) (b : Finite44 B L) :
    Finite44 (fun n => A n*B n) (K*L) := by
  refine ⟨mul_nonneg a.1 b.1,fun d hd => ?_⟩
  have k := a.1
  have l := b.1
  let t := d/(L+K+1)
  have p : 0<t := by unfold t; positivity
  obtain ⟨C,f,h,c⟩ := a.2 t p
  obtain ⟨D,g,j,e⟩ := b.2 t p
  refine ⟨_,_,blocks_mul h j,?_⟩
  filter_upwards [c,e] with n u v
  apply widen44 (short_row_mul u v) le_rfl
  rw [←add_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) p.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : L+K+1≠0))

theorem spatial44 {A B : ∀ n,Sqₙ n} {K : ℝ} (k : 0≤K)
    (a : ∀ n,ReturnFrame (A n) K)
    (gap : Tendsto (fun n => hsDistance (A n) (B n)) atTop (𝓝 0))
    (pol : ∀ d : ℝ,0<d → d≤1 → ∃ P : SpatialPolynomial,∀ n,
      RowHSApprox (vol n) (B n) P.matrix (K+2) (Real.sqrt 2*(2*d))) :
    Finite44 A (K+2) := by
  refine ⟨by positivity,fun d hd => ?_⟩
  let t := min 1 (d/8)
  have p : 0<t := by unfold t; positivity
  obtain ⟨P,h⟩ := pol t p (min_le_left _ _)
  refine ⟨_,_,spatial_blocks P,?_⟩
  filter_upwards [gap.eventually_lt_const (half_pos hd)] with n e
  refine ⟨(h n).pos,fun z => (a n z).trans (mul_le_mul_of_nonneg_right
    (by linarith : K≤K+2) (coeff_nonneg _)),(h n).second,?_⟩
  rw [short_square_gap]
  have b := (h n).gap
  rw [short_square_gap] at b
  have v : Real.sqrt 2≤2 := by norm_num [Real.sqrt_le_iff]
  have u : t≤d/8 := min_le_right _ _
  exact (hs_distance_triangle _ (B n) _).trans
    ((add_le_add e.le b).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr v) p.le]))

variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
  (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
local notation "X₀" => fun n => nativeTwoTime (W n) (physicalHartree n (m n) p zero_le_one (a n) (s n))⁻¹
include scale

theorem finite44_chart : Finite44 (fun n => complexChart (W n)) (forwardCost ν 1+2) := by
  have k := zero_le_one.trans (forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1))
  apply spatial44 k (fun n => row_frame_of_pair k (matrix_pair_of_action
    (hartree_chart_action p (a n) (s n)))) (physical_chart_limit p a s scale m)
  intro d h l
  obtain ⟨_,D,_,b⟩ := spatial_inputs p 0 h
  exact ⟨D,fun _ => shift_grid_rows k (matrix_pair_of_action (bare_chart_action p)) h.le l D
    (spatial_grid_error _ _ (bare_chart_multiplier p) D h.le b)⟩

theorem finite44_cov {t : ℝ} (ht : 0≤t) :
    Finite44 (fun n => X₀ n t) (shortPropagationBound ν+2) := by
  have k : 0≤shortPropagationBound ν := (sq_nonneg _).trans (le_max_left _ _)
  have g : Tendsto (fun n => hsDistance (X₀ n t) (periodicTwoTime ν t)) atTop (𝓝 0) := by
    have h := (((flight_coupling_limits a scale).1.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt).const_mul
        (shortCovarianceCost ν*(1+t)))
    simp only [Real.sqrt_zero,add_zero,mul_zero] at h
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => short_covariance_distance p (a n) (s n) ht) h
  apply spatial44 k (fun n => row_frame_of_pair k (matrix_pair_mono
    (native_two_time_bound p (a n) (s n) ht) (le_max_left _ _))) g
  intro d h l
  obtain ⟨D,_,b,_⟩ := spatial_inputs p t h
  exact ⟨D,fun _ => shift_grid_rows k (matrix_pair_mono (periodic_two_time_bound p ht)
    (le_max_right _ _)) h.le l D (spatial_grid_error _ _ (periodic_line_action p t) D h.le b)⟩

end
end SlabHeat3D.EulerSum
