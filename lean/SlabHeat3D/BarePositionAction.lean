import SlabHeat3D.BarePositionLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "D" => bareJointDiagonal

/-- The joint class is the prescribed wave operator on almost every
position slice. In particular its sign is independent of the window. -/
def BarePositionAction (ν : ℝ) (p : 0<ν) (f : Fn) (z : H) : Prop :=
  ∀ᵐ X ∂cellLaw,∃ u : MemLp (fun k => f (X,k)) 2 waveLaw,
    (fun k => z (X,k)) =ᵐ[waveLaw] ⇑(bareCollisionOperator ν p (u.toLp _))

theorem bare_position_action (p : 0<ν) {C : ℝ} {f : Fn}
    (d : ∀ L,MemLp (D ν L f) 2 μ) (a : ∀ L,0≤L → BareStrongRead ν p C L f)
    {y : H} (t : Tendsto (fun n : ℕ => (d n).toLp _) atTop (𝓝 y)) :
    BarePositionAction ν p f (-y) := by
  obtain ⟨j,hj,b⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  have e : ∀ᵐ x ∂μ,Tendsto (fun n => D ν (j n) f x) atTop (𝓝 (y x)) := by
    filter_upwards [b,ae_all_iff.2 (fun n => (d (j n)).coeFn_toLp)] with x v w
    exact v.congr (fun n => w n)
  unfold BareStrongRead at a
  unfold BarePositionAction
  filter_upwards [Measure.ae_ae_of_ae_prod e,Measure.ae_ae_of_ae_prod (Lp.coeFn_neg y),
    ae_all_iff.2 (fun n => a (j n) (by positivity))] with X v w h
  obtain ⟨u,_,_⟩ := h 0
  let A := bareCollisionOperator ν p (u.toLp _)
  have q (n) : MemLp (bareTimeDiagonal ν (j n) f X) 2 waveLaw := (h n).choose_spec.choose
  have lim : Tendsto (fun n => (q n).toLp _) atTop (𝓝 (-A)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      ((bare_position_rate C ‖u.toLp _‖).comp
        (tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop))
    rw [dist_eq_norm,sub_neg_eq_add]
    exact (h n).choose_spec.choose_spec
  have ae : ∀ᵐ k ∂waveLaw,Tendsto (fun n => (q n).toLp _ k) atTop (𝓝 (y (X,k))) := by
    filter_upwards [v,ae_all_iff.2 (fun n => (q n).coeFn_toLp)] with k r s
    exact r.congr (fun n => (s n).symm)
  have eq := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_ae (fun n => Lp.aestronglyMeasurable _) ae)
    (tendstoInMeasure_of_tendsto_Lp lim)
  refine ⟨u,?_⟩
  filter_upwards [w,eq,Lp.coeFn_neg A] with k i h₁ h₂
  change (-y) (X,k)=A k
  rw [i,Pi.neg_apply,h₁,h₂,Pi.neg_apply,neg_neg]

end
end SlabHeat3D
