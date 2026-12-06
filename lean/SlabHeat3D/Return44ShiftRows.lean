import SlabHeat3D.Return44Covariance
import SlabHeat3D.Return44Polynomials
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
local notation "SiteRows" => fun n => Iₙ n → Jₙ n → ℂ
local notation "FourRows" => fun n => Fin 4 → SiteRows n

def shifts44 (R : ∀ n,FourRows n) (Q : ∀ n,SiteRows n) : Prop :=
  (∀ j,∃ f,HasShortRows (m:=m) (fun n => R n j) f) ∧ ∃ g,HasShortRows Q g

theorem select44 {B : ∀ n,Sqₙ n} {f : Symb} (h : HasBlocks B f) (i : Bool) :
    ∃ g,HasShortRows (m:=m) (fun n l => B n (energyIndex i l)) g :=
  ⟨fun x => f x i,h i⟩

def rowBound44 (ν K : ℝ) :=
  let d := forwardCost ν 1+2
  let x := shortPropagationBound ν+2
  let u := x*d*d
  max x (max u (K*d*u))

variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
  (s : ∀ n,3*ε n<ν^4) (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n => hartreeEnergyRoot n (m n) p zero_le_one (a n) (s n)
include scale

theorem finite44_rows {A : ∀ n,Sqₙ n} {K : ℝ} (h : Finite44 A K)
    {t : ℝ} (ht : 0≤t) {d : ℝ} (hd : 0<d) :
    ∃ (R : ∀ n,FourRows n) (Q : ∀ n,SiteRows n),shifts44 R Q ∧
      ∀ᶠ n in atTop,
        (∀ j,RowHSApprox (vol n) (native44 (W n) (A n) t j) (R n j) (rowBound44 ν K) d) ∧
        RowHSApprox (vol n) (cov44 (W n)) (Q n) (rowBound44 ν K) d := by
  have c := finite44_chart (m:=m) p a s scale
  have u := (((finite44_cov (m:=m) p a s scale ht).mul c).mul c)
  obtain ⟨D,g,k,b⟩ := u.2 d hd
  obtain ⟨Y,f,l,y⟩ := (((h.mul c).mul u).2 d hd)
  obtain ⟨Z,z,i,r⟩ := (finite44_cov (m:=m) p a s scale (le_refl 0)).2 d hd
  refine ⟨fun n => rows44 (D n) (Y n),fun n j => Z n (.inl j),⟨?_,select44 i false⟩,?_⟩
  · intro j
    unfold rows44
    by_cases e : j=3
    · simp only [if_pos e]
      exact select44 l true
    · simp only [if_neg e]
      exact select44 k false
  filter_upwards [b,y,r] with n he hy hz
  constructor
  · intro j
    rw [native44_product p (a n) (s n),evolution44_cov p (a n) (s n)]
    unfold rows44
    by_cases e : j=3
    · simp only [if_pos e]
      exact widen44 (short_momentum_rows hy) ((le_max_right _ _).trans (le_max_right _ _)) le_rfl
    · simp only [if_neg e]
      exact widen44 (short_position_rows he) ((le_max_left _ _).trans (le_max_right _ _)) le_rfl
  · rw [cov44_zero p (a n) (s n)]
    exact widen44 (short_position_rows hz) (le_max_left _ _) le_rfl

omit scale in
/-- The size threshold here is independent of outer time. This is
needed for domination on a fixed interval in (124). -/
theorem uniform44_rows {A : ∀ n,Sqₙ n} {K : ℝ} (h : Finite44 A K) :
    ∀ᶠ n in atTop,∀ t,0≤t →
      (∀ j,ReturnFrame (native44 (W n) (A n) t j) (rowBound44 ν K)) ∧
      ReturnFrame (cov44 (W n)) (rowBound44 ν K) := by
  obtain ⟨_,_,_,v⟩ := h.2 1 zero_lt_one
  filter_upwards [v] with n b
  intro t ht
  let D := complexChart (W n)
  let X := nativeTwoTime (W n) (physicalHartree n (m n) p zero_le_one (a n) (s n))⁻¹
  have dp := zero_le_one.trans (forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1))
  have cp : RowHSApprox (vol n) D D (forwardCost ν 1+2) 0 :=
    widen44 (row_approx_same _ dp (row_frame_of_pair dp
      (matrix_pair_of_action (hartree_chart_action p (a n) (s n))))) (by linarith) le_rfl
  have xp : 0≤shortPropagationBound ν := (sq_nonneg _).trans (le_max_left _ _)
  have x (u : ℝ) (hu : 0≤u) : RowHSApprox (vol n) (X u) (X u) (shortPropagationBound ν+2) 0 :=
    widen44 (row_approx_same _ xp (row_frame_of_pair xp (matrix_pair_mono
      (native_two_time_bound p (a n) (s n) hu) (le_max_left _ _)))) (by linarith) le_rfl
  have e := short_row_mul (short_row_mul (x t ht) cp) cp
  have y := short_row_mul (short_row_mul b cp) e
  constructor
  · intro j
    rw [native44_product p (a n) (s n),evolution44_cov p (a n) (s n)]
    unfold rows44
    by_cases o : j=3
    · simp only [if_pos o]
      exact (widen44 (short_momentum_rows y) ((le_max_right _ _).trans (le_max_right _ _)) le_rfl).first
    · simp only [if_neg o]
      exact (widen44 (short_position_rows e) ((le_max_left _ _).trans (le_max_right _ _)) le_rfl).first
  · rw [cov44_zero p (a n) (s n)]
    exact (widen44 (short_position_rows (x 0 le_rfl)) (le_max_left _ _) le_rfl).first

end
end SlabHeat3D.EulerSum
