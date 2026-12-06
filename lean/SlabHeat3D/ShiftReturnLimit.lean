import SlabHeat3D.ShiftFrozenBlocks
import SlabHeat3D.ShiftIntegralSymbol
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open scoped Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- At a fixed cutoff the actual interval eventually has this length,
including the degenerate clock B = 0. -/
def shiftSpan (B L : ℝ) := if B=0 then 0 else L

theorem shift_span_eventually {B L : ℝ} (b : 0≤B) (l : 0≤L) :
    0≤shiftSpan B L ∧ ∀ᶠ n : ℕ in atTop,min L (B*n)=shiftSpan B L := by
  rcases b.eq_or_lt with e|e
  · subst B
    simp [shiftSpan,min_eq_right l]
  simp only [shiftSpan,if_neg e.ne']
  refine ⟨l,?_⟩
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop e).eventually
    (eventually_ge_atTop L)] with n h
  exact min_eq_left h

/-- R13 (115) after freezing. Keep the exact polynomial symbol, including
both polarizations, for the subsequent comparison to (77)–(80). -/
def FrozenReturn {ν : ℝ} (hν : 0<ν) {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (B L η : ℝ) (F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ)
    (f : ℕ → Sym) : Prop :=
  let l := shiftSpan B L
  ∀ r : ℝ,0<r → ∀ᶠ j in atTop,∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∀ {ι : Type} [Fintype ι] {D Z : SpatialPolynomial}
      {X : ι → SpatialPolynomial} {w : ι → ℝ → ℝ},ShiftRule ν l δ D Z X w →
      ∃ (κ : Type) (_ : Fintype κ) (Q : κ → SlabMode),
        (∀ x a b,slabSymbol Q x a b=shiftIntegralSymbol l D Z X w (f j) x a b) ∧
        (∀ a,∃ p : ℤ,∃ c : ℂ,∀ y,(Q a).coeff y=c*fourier p (unitAngle y)) ∧
        ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
          let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
          let T := B*n
          let H := integratedHessian (Ioc 0 (min L T)) (fourthOutput U (F n U)) (η/n)
          hsDistance H (slabQuantize Q)<r ∧
          ‖sourceRead ν 1 (ε n) T (η/n) (cutReturn U (F n U) (min L T) 0 (η/n))-
            sourceRead ν 1 (ε n) T (η/n) (fourthWick U (slabQuantize Q))‖<r

theorem shift_return_limit {ν B L η : ℝ} (hν : 0<ν) {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (hb : 0≤B) (hl : 0≤L) (hm : Tendsto m atTop atTop)
    (F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ)
    {τ : ℕ → Type} [∀ j,Fintype (τ j)] (P : ∀ j,τ j → SlabMode)
    (blocks : ∀ j,HasBlocks (m:=m) (fun _ => slabQuantize (P j)) (fun x => slabSymbol (P j) x))
    (prev : ∀ r : ℝ,0<r → ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
      shortTestGap U ν (ε n) B L (η/n) (F n U) (slabQuantize (P j))<r) :
    FrozenReturn hν he B L η F (fun j x => slabSymbol (P j) x) := by
  unfold FrozenReturn
  intro l r rp
  obtain ⟨lp,span⟩ := shift_span_eventually hb hl
  let C := 1+shortSourceCost ν B
  have one : 1≤C := le_add_of_nonneg_right (short_source_cost_nonneg ν B)
  have cp : 0<C := zero_lt_one.trans_le one
  let e := r/C/3
  have ep : 0<e := by unfold e; positivity
  filter_upwards [prev e ep] with j hj
  obtain ⟨K,k,a⟩ := slab_quantize_bound (P j)
  filter_upwards [shift_cost_small ν l K ep] with δ d
  intro ι fi D Z X w rule
  obtain ⟨κ,fk,Q,sym,coeff,lim⟩ :=
    shift_freeze_blocks (shift_integral_blocks hm l D Z X w (blocks j))
  letI := fk
  refine ⟨κ,fk,Q,sym,coeff,?_⟩
  filter_upwards [hj,span,lim.eventually_lt_const ep,eventually_gt_atTop 0] with n b t q hn
  obtain ⟨s,u⟩ := b
  refine ⟨s,?_⟩
  intro U T H
  let A : Matrix (E n) (E n) ℂ := slabQuantize (P j)
  have v : hsDistance H (periodicIntegral ν (min L T) A)<e := (le_max_left _ _).trans_lt u
  rw [show min L T=l from t] at v
  have g := (shift_short_integral hν lp d.1.le d.2.1 rule k
    (A:=A) (matrix_pair_of_action (a n (m n)))).trans_lt d.2.2
  have z : hsDistance H (slabQuantize Q)<r/C := by
    refine (hs_distance_triangle H (periodicIntegral ν l A) _).trans_lt ?_
    have y := (hs_distance_triangle (periodicIntegral ν l A)
      (shiftIntegral l D Z X w A) (slabQuantize Q)).trans_lt (add_lt_add g q)
    exact (add_lt_add v y).trans_eq (by unfold e; ring)
  have small := (lt_div_iff₀' cp).mp z
  have hp : 0≤hsDistance H (slabQuantize Q) := Real.sqrt_nonneg _
  exact ⟨(le_mul_of_one_le_left hp one).trans_lt small,
    (short_read_hs hν (he n) s hn hb (η/n) H (slabQuantize Q)).trans_lt
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp).trans_lt small)⟩

end
end SlabHeat3D
