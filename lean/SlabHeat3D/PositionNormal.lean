import SlabHeat3D.PositionRestriction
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

theorem pure_position_projected (U : Matrix I I ℝ) {a : SlotArray J (d+2)}
    (ha : SlotSymmetric a) (pa : PositionOnly a) {f : Ph → ℝ} (hf : Pol (d+2) f)
    (e : v hf.temperate=(O U a).val) (x : Ph) : f x=f (x.1,0) := by
  apply momentum_constant hf.temperate _ x
  intro i y
  have k : momentumSlice i a=0 := position_slice_zero pa i
  cases d with
  | zero =>
    obtain ⟨r,hr,w⟩ := slot_momentum_remainder hν hg he U i ha hf e
    have z : momentumD i r=fun _ => 0 := hr.derivative_zero _
    rw [w,k,z]
    simp [energySlots,slotEval,slotPair]
  | succ d =>
    have t := slot_momentum_lowering hν hg he U i ha hf e
    have z : (O U (0 : SlotArray J (d+2))).val=0 := grade_value_zero hν hg he U (d+1)
    rw [k,z,smul_zero] at t
    have q := ParityPolynomial.zero (E:=Ph) 0
    have u : v q.temperate=0 := by
      apply Lp.ext
      filter_upwards [(physical_trial_L2 hν hg he q.temperate).coeFn_toLp,Lp.coeFn_zero ℝ 2 G] with z l r
      unfold realTrial
      rw [l,r]
      rfl
    exact congrFun (real_trial_faithful hν hg he (hf.derivative (momentumDirection i)).temperate
      q.temperate (t.trans u.symm)) y

def positionTop (U : Matrix I I ℝ) (a : SlotArray J d) (q : Conf) := energySlots U a (q,0)

theorem position_top_degree (U : Matrix I I ℝ) (a : SlotArray J d) :
    CP d (positionTop U a) :=
  parity_pullback (energy_slots_degree U a) (ContinuousLinearMap.inl ℝ Conf Conf)

/-- Only the original normalized position law occurs in these equations. -/
def PositionNormal (ν g ε : ℝ) (U : Matrix I I ℝ) :
    (k : ℕ) → SlotArray J (k+1) → (Conf → ℝ) → Prop
  | 0,a,f => f=positionTop U a
  | k+1,a,f => CP k (fun q => positionTop U a q-f q) ∧
    ∀ r,CP k r → (∫ q,r q*f q ∂slabPositions n M ν g ε)=0

theorem position_normal_degree (U : Matrix I I ℝ) {a : SlotArray J (d+1)} {f : Conf → ℝ}
    (p : PositionNormal ν g ε U d a f) : CP (d+1) f := by
  cases d with
  | zero => rw [PositionNormal] at p; rw [p]; exact position_top_degree U _
  | succ k =>
    rw [PositionNormal] at p
    simpa only [sub_sub_cancel] using (position_top_degree U a).sub p.1.pad

theorem position_normal_exists (U : Matrix I I ℝ) {a : SlotArray J (d+1)}
    (ha : SlotSymmetric a) (pa : PositionOnly a) :
    ∃ f, PositionNormal ν g ε U d a f ∧ ∃ hf : Pol (d+1) (fun x => f x.1),
      v hf.temperate=Y U d a := by
  have lift (p : Ph → ℝ) (hp : Pol (d+1) p) (e : v hp.temperate=Y U d a)
      (q : ∀ x,p x=p (x.1,0)) :
      ∃ hf : Pol (d+1) (fun x => p (x.1,0)),v hf.temperate=Y U d a := by
    have w : (fun x : Ph => p (x.1,0))=p := funext fun x => (q x).symm
    rw [w]
    exact ⟨hp,e⟩
  cases d with
  | zero =>
    exact ⟨positionTop U a,rfl,lift _ (energy_slots_degree U a) rfl (pure_position_raw U ha pa)⟩
  | succ k =>
    obtain ⟨r,hr,e⟩ := slot_lower_correction hν hg he U a
    let f := fun x => energySlots U a x-r x
    have hf : Pol (k+2) f := (energy_slots_degree U a).sub hr.pad
    have t := pure_position_projected hν hg he U ha pa hf e
    refine ⟨fun q => f (q,0),?_,lift f hf e t⟩
    rw [PositionNormal]
    constructor
    · simp only [positionTop,f,sub_sub_cancel]
      exact parity_pullback hr (ContinuousLinearMap.inl ℝ Conf Conf)
    · intro b hb
      have m : v hf.temperate ∈ Q k := by rw [e]; exact (O U a).property
      have w := (real_trial_orthogonal hν hg he hf.temperate).mp m.2 _
        (parity_pullback hb (ContinuousLinearMap.fst ℝ Conf Conf))
      have c : Continuous (fun q : Conf => b q*f (q,0)) :=
        hb.temperate.1.continuous.mul (hf.temperate.1.continuous.comp (continuous_id.prodMk continuous_const))
      rw [←position_expectation hν hg he c]
      refine Eq.trans (integral_congr_ae (ae_of_all _ (fun x => ?_))) w
      exact congrArg (b x.1 * ·) (t x).symm


end
end SlabHeat3D
