import SlabHeat3D.SlotStrongTest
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

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "A" => (U)⁻¹
local notation "R" => raiseCost ν (d+1)

theorem physical_adjoint_discrepancy (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {D δ : ℝ} (hD : 0≤D) (small : D≤1/2) (hd : 0≤δ)
    (low : SlotGramBound hν hg he U d D) (high : SlotGramBound hν hg he U (d+2) δ) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (π₁ d w+ε • (O U (slotAdjoint A b)).val)≤
      2*(ε*(D*slotSize V (slotAdjoint A b)+δ*R*slotSize V b)) := by
  have r := physical_return_test hν hg he hs hn hb hp e (t:=1) hD hd
    (fun _ ha => (slot_gram_comparison hν hg he low small ha).1)
    (fun a ha => by rw [one_mul]; exact low a _ ha (slot_adjoint_symmetric A b))
    (fun a _ => high _ b (slot_raise_symmetric A a) hb)
  simpa only [mul_one] using r

theorem physical_downward_size (hn : 0<n) {b : SlotArray J (d+4)} (hb : SlotSymmetric b)
    {p : Ph → ℝ} (hp : Pol (d+4) p) (e : v hp.temperate=(O U b).val)
    {C : ℝ} (hc : 0≤C)
    (lower : ∀ a : SlotArray J (d+2), SlotSymmetric a → slotSize V a≤2*volumeNorm V (O U a).val)
    (high : ∀ a : SlotArray J (d+2), SlotSymmetric a →
      |slotGramError hν hg he U (slotRaise A a) b|≤C*ε*slotSize V (slotRaise A a)*slotSize V b) :
    let w := v (physical_trial_generator_temperate ν g ε 0 hp.temperate)
    volumeNorm V (π₁ d w)≤
      2*pairCost ν (d+1)*ε*√(sameSiteSq A b/V)+2*C*R*ε^2*slotSize V b := by
  have r := physical_return_test hν hg he hs hn hb hp e (t:=0) (D:=1) zero_le_one
    (mul_nonneg hc he) lower
    (fun a _ => by
      rw [zero_mul,zero_sub,abs_neg,one_mul]
      exact slot_metric_abs slab_volume_pos a _) high
  simp only [mul_zero,zero_smul,add_zero,one_mul] at r
  have u := physical_return_size hν hg he hs b
  exact r.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left u (C*ε*R*slotSize V b)) he) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))


end
end SlabHeat3D
