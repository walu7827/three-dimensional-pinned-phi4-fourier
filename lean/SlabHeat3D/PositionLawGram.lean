import SlabHeat3D.PositionNormal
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
local notation "Conf" => Field n M
local notation "CP" => ParityPolynomial (Field n M)
local notation "μq" => slabPositions n M ν g ε

include hν hg he in
theorem position_normal_unique (U : Matrix I I ℝ) {a : SlotArray J (d+1)} {f r : Conf → ℝ}
    (p : PositionNormal ν g ε U d a f) (s : PositionNormal ν g ε U d a r) : f=r := by
  have hf := position_normal_degree U p
  have hr := position_normal_degree U s
  cases d with
  | zero =>
    rw [PositionNormal] at p s
    exact p.trans s.symm
  | succ k =>
    rw [PositionNormal] at p s
    have m : CP k (fun q => f q-r q) := by
      have w := s.1.sub p.1
      simp only [sub_sub_sub_cancel_left] at w
      exact w
    let L := ContinuousLinearMap.fst ℝ Conf Conf
    have u := parity_pullback hf L
    have w := parity_pullback hr L
    have b := parity_pullback m L
    have t : v b.temperate=v u.temperate-v w.temperate := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (v u.temperate) (v w.temperate),
        (physical_trial_L2 hν hg he u.temperate).coeFn_toLp,
        (physical_trial_L2 hν hg he w.temperate).coeFn_toLp,
        (physical_trial_L2 hν hg he b.temperate).coeFn_toLp] with x l i j h
      rw [l,Pi.sub_apply]
      unfold realTrial
      rw [i,j,h]
    have c := m.temperate.1.continuous
    have e : ⟪v b.temperate,v b.temperate⟫_ℝ=0 := by
      conv_lhs => rhs; rw [t]
      rw [inner_sub_right,real_trial_inner,real_trial_inner]
      have q := (position_expectation hν hg he (c.mul hf.temperate.1.continuous)).trans (p.2 _ m)
      have z := (position_expectation hν hg he (c.mul hr.temperate.1.continuous)).trans (s.2 _ m)
      exact (congrArg₂ (· - ·) q z).trans (sub_self _)
    have h := real_trial_faithful hν hg he u.temperate w.temperate
      (sub_eq_zero.mp (t.symm.trans (inner_self_eq_zero.mp e)))
    exact funext fun q => congrFun h (q,0)

theorem position_law_gram (U : Matrix I I ℝ) {a b : SlotArray J (d+1)}
    (ha : SlotSymmetric a) (hb : SlotSymmetric b) (pa : PositionOnly a) (pb : PositionOnly b)
    {f r : Conf → ℝ} (p : PositionNormal ν g ε U d a f) (s : PositionNormal ν g ε U d b r) :
    ⟪Y U d a,Y U d b⟫_ℝ=∫ q,f q*r q ∂μq := by
  obtain ⟨f',p',u,e⟩ := position_normal_exists hν hg he U ha pa
  obtain ⟨r',s',w,t⟩ := position_normal_exists hν hg he U hb pb
  rw [position_normal_unique hν hg he U p p',position_normal_unique hν hg he U s s',←e,←t,real_trial_inner]
  exact position_expectation hν hg he
    ((position_normal_degree U p').temperate.1.continuous.mul
      (position_normal_degree U s').temperate.1.continuous)


end
end SlabHeat3D
