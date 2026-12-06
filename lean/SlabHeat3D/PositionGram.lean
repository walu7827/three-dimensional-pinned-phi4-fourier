import SlabHeat3D.GramSlices
import SlabHeat3D.SectorMetric
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "H" => Lp ℝ 2 G
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "O" => slotObservable hν hg he
local notation "V" => slabVolume n M
local notation "Y" => gradeValue hν hg he
local notation "F" => gramDefect hν hg he

theorem gram_momentum_compatible (U : Matrix I I ℝ) : MomentumCompatible (F U) where
  symm _ _ := gram_column_symmetric hν hg he U
  exchange _ a b _ _ := gram_column_exchange hν hg he U a b
  zero := gram_column_zero hν hg he U
  base a _ := gram_slice_base hν hg he U a
  step _ _ ha := gram_slice_step hν hg he U ha

/-- Test only arrays with position labels in every slot. The index k
stands for degree k+1, including the linear second moment at k=0. -/
def PositionGramBound (U : Matrix I I ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ a b : SlotArray J (k+1), SlotSymmetric a → SlotSymmetric b → PositionOnly a → PositionOnly b →
    |⟪Y U k a,Y U k b⟫_ℝ/V-slotMetric V a b|≤δ*slotSize V a*slotSize V b

theorem gram_metric_all_degrees (U : Matrix I I ℝ) (a b : SlotArray J (d+1)) :
    slotMetric V a (F U d b)=⟪Y U d a,Y U d b⟫_ℝ/V-slotMetric V a b := by
  rw [slotMetric,gram_column_pair,slotMetric,mul_sub,
    mul_div_cancel₀ _ (by positivity : ((d+1).factorial:ℝ)≠0),sub_div]

theorem position_gram_pair {U : Matrix I I ℝ} {δ : ℝ} (p : PositionGramBound hν hg he U d δ) :
    PositionPairBound V (F U d) δ := by
  intro a b ha hb pa pb
  rw [gram_metric_all_degrees]
  exact p a b ha hb pa pb

theorem gram_sector_square {U : Matrix I I ℝ} {δ : ℝ} (hd : 0≤δ)
    (p : ∀ k≤d,PositionGramBound hν hg he U k δ)
    {a : SlotArray J (d+1)} (ha : SlotSymmetric a) (w : ℕ → ℝ) (hw : ∀ k,0≤w k) :
    countSquare w (F U d a)≤δ^2*countSquare w a := by
  have h := gram_momentum_compatible hν hg he U
  exact compatible_count_bound h (fun k hk => compatible_position_square h slab_volume_pos hd
    (position_gram_pair hν hg he (p k hk))) ha w hw

theorem full_gram_of_positions {U : Matrix I I ℝ} {δ : ℝ} (hd : 0≤δ)
    (p : ∀ k≤d+1,PositionGramBound hν hg he U k δ) : SlotGramBound hν hg he U d δ := by
  intro a b _ hb
  rw [←gram_column_metric]
  exact compatible_pair_bound (gram_momentum_compatible hν hg he U) slab_volume_pos hd
    (fun k hk => position_gram_pair hν hg he (p k hk)) a b hb

theorem gram_no_position_cross (U : Matrix I I ℝ) {a b : SlotArray J (d+1)}
    (hb : SlotSymmetric b) (pb : PositionOnly b) (pa : positionPart a=0) :
    ⟪Y U d a,Y U d b⟫_ℝ=0 := by
  have e := compatible_position_only (gram_momentum_compatible hν hg he U) hb pb
  have z {c : SlotArray J (d+1)} (hc : PositionOnly c) : slotPair a c=0 := by
    rw [←position_pair_left hc,pa]
    simp [slotPair]
  have q := z e
  rw [gram_column_pair,z pb,sub_zero,div_eq_zero_iff] at q
  exact q.resolve_right (by positivity)


end
end SlabHeat3D
