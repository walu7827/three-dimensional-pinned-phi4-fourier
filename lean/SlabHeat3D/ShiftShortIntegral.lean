import SlabHeat3D.ShiftShortRows
import SlabHeat3D.ShiftTimeCover
import SlabHeat3D.ShiftTimeIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Sq" => Matrix J J ℂ

/-- The chart and zero-time line are fixed. On the support of each
time weight the corresponding finite translation approximates the line.
All choices precede both lattice sizes. -/
structure ShiftRule {ι : Type} [Fintype ι] (ν L δ : ℝ) (D Z : SpatialPolynomial)
    (X : ι → SpatialPolynomial) (w : ι → ℝ → ℝ) : Prop where
  cont : ∀ i,Continuous (w i)
  pos : ∀ i t,0≤w i t
  total : ∀ t ∈ Icc (0:ℝ) L,∑ i,w i t=1
  chart : ∀ x a b,‖bareSymbol ν x a b-slabSymbol D.terms x a b‖≤δ
  zero : ∀ x a b,‖lineSymbol ν 0 x a b-slabSymbol Z.terms x a b‖≤δ
  line : ∀ i t,w i t≠0 → ∀ x a b,‖lineSymbol ν t x a b-slabSymbol (X i).terms x a b‖≤δ

theorem shift_rule_exists {ν L δ : ℝ} (hν : 0<ν) (p : 0≤L) (d : 0<δ) :
    ∃ (ι : Type) (_ : Fintype ι) (D Z : SpatialPolynomial)
      (X : ι → SpatialPolynomial) (w : ι → ℝ → ℝ),ShiftRule ν L δ D Z X w := by
  obtain ⟨Z,D,z,b⟩ := spatial_inputs hν 0 d
  choose r rp h using shift_line_near hν (half_pos d)
  obtain ⟨ι,fi,u,w,c,q,s,v⟩ := shift_time_cover p r rp
  letI := fi
  choose X Y a _ using fun i => spatial_inputs hν (u i) (half_pos d)
  refine ⟨ι,fi,D,Z,X,w,c,q,s,b,z,?_⟩
  intro i t ht x j k
  exact (norm_sub_le_norm_sub_add_norm_sub _ (lineSymbol ν (u i) x j k) _).trans
    ((add_le_add (h _ _ (v i t ht) x j k) (a i x j k)).trans_eq (add_halves _))

def shiftIntegral {ι : Type} [Fintype ι] (L : ℝ) (D Z : SpatialPolynomial)
    (X : ι → SpatialPolynomial) (w : ι → ℝ → ℝ) (A : Sq) : Sq :=
  fun a b => ∑ i,(∫ t in Ioc 0 L,(w i t:ℂ))*shiftOutput D (X i) Z A a b

theorem shift_short_integral {ν L δ K : ℝ} (hν : 0<ν) (p : 0≤L) (d : 0≤δ) (u : δ≤1)
    {ι : Type} [Fintype ι] {D Z : SpatialPolynomial} {X : ι → SpatialPolynomial}
    {w : ι → ℝ → ℝ} (h : ShiftRule ν L δ D Z X w)
    {A : Sq} (k : 0≤K) (a : PairBound A K) :
    hsDistance (periodicIntegral ν L A) (shiftIntegral L D Z X w A)≤L*shiftOutputCost ν K δ :=
  shift_integral_gap p (fun t => periodicOutput ν A t) (periodic_output_cont ν A)
    (fun i => shiftOutput D (X i) Z A) w h.cont h.pos h.total
    (fun t ht i b => shift_output_gap hν k a d u ht.1 D (X i) Z h.chart (h.line i t b) h.zero)

theorem shift_cost_small (ν L K : ℝ) {r : ℝ} (p : 0<r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ ∧ δ≤1 ∧ L*shiftOutputCost ν K δ<r := by
  have c : Continuous (fun d => L*shiftOutputCost ν K d) := by
    unfold shiftOutputCost
    dsimp only
    fun_prop
  have h : L*shiftOutputCost ν K 0<r := by simpa [shiftOutputCost] using p
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
    (c.continuousAt.tendsto.eventually_lt_const h).filter_mono nhdsWithin_le_nhds]
    with δ v b e
  exact ⟨v,b.le,e⟩

end
end SlabHeat3D
