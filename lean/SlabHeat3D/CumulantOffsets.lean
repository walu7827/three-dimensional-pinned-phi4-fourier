import SlabHeat3D.OffsetWeight
import SlabHeat3D.StaticHarmonic
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M

variable {ν g ε D : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4) (hd : 0≤D)
local notation "c" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε c
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "L" => max D (1+6*(1/ν^2))
variable {α : Type*} [DecidableEq α]

include hd in
private theorem endpoint_difference (s : Finset α) {x : α} (hx : x ∈ s)
    (loc : α → S) (F : α → Phase n M → ℝ) (hf : ∀ j,SiteTest (loc j) D (F j)) :
    |jointCumulant (gibbs n M ν g ε) F s-jointCumulant (referenceGibbs U) F s| ≤
      ε*(rankPrefactor ν g L (s.card+1)*tailCost ν g (s.card+1))*
        ∏ j ∈ s,siteTail ν g (s.card+1) (loc x) (loc j) := by
  let K := rankPrefactor ν g L (s.card+1)*tailCost ν g (s.card+1)
  let R := ∏ j ∈ s,siteTail ν g (s.card+1) (loc x) (loc j)
  let d := fun t => -ε*∑ i,insertedOnce c (μ t) F s i
  have bound : ∀ t ∈ Set.Ico (0:ℝ) 1,‖d t‖≤ε*K*R := by
    intro t ht
    have ht' := Set.Ico_subset_Icc_self ht
    have b := sum_inserted_once hν hg he hs ht' hd loc F hf s hx
      (hartree_gradient_covariance hν hg he hs ht')
    rw [show d t= -ε*∑ i,insertedOnce c (μ t) F s i from rfl,Real.norm_eq_abs,
      abs_mul,abs_neg,abs_of_nonneg he,mul_assoc ε K R]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans b) he
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (inserted_derivatives hν hg he hs loc F hf s hx t ht).1)
    bound 1 ⟨zero_le_one,le_rfl⟩
  rw [static_law_actual,static_law_harmonic hν hg he hs,Real.norm_eq_abs,sub_zero,mul_one] at h
  exact h

variable {K : Type*} [Fintype K] [DecidableEq K]
  (s : Finset α) (x : α) (e : K ↪ α) (hx : x ∈ s) (labels : s.erase x=univ.map e)
  (loc : Site n M → (K → Site n M) → α → Site n M) (fixed : ∀ p z,loc p z x=p)
  (free : ∀ p z k,loc p z (e k)=z k)
  (F : Site n M → (K → Site n M) → α → Phase n M → ℝ)
  (hf : ∀ p z j,SiteTest (loc p z j) D (F p z j))

include hν hg he hs hd hx labels fixed free hf

/-- The same exponential offset majorant works at every center and at
both endpoints of the original Hartree interpolation. -/
theorem cumulant_offset_bound {y : α} (hy : y ∈ s) (ne : x≠y)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    WeightBound (fun p z => (jointCumulant (μ t) (F p z) s : ℂ))
      (summedRankCost ν g D s.card) := by
  have hv : ∀ i,0≤c i := fun i => ((physical_hartree_self_consistent hν hg he hs).1 i).1.le
  apply anchored_weight_bound hν hg (card_pos.mpr ⟨x,hx⟩) s x e hx labels loc fixed free
    (rank_prefactor_nonneg hν hg hd _)
  intro p z
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact anchored_rank_decay hν hg he c hv ht hd (loc p z) (F p z) (hf p z) s
    (hartree_gradient_covariance hν hg he hs ht) hx hy ne

/-- The small factor required when a block changes from harmonic to actual.
The absolute offset sum is taken after bounding uniformly in the center. -/
theorem cumulant_offset_difference :
    WeightBound (fun p z => ((jointCumulant (gibbs n M ν g ε) (F p z) s-
      jointCumulant (referenceGibbs U) (F p z) s : ℝ) : ℂ))
      (ε*summedRankCost ν g L (s.card+1)) := by
  have r : 0<s.card := card_pos.mpr ⟨x,hx⟩
  have b := rank_prefactor_nonneg hν hg (hd.trans (le_max_left D (1+6*(1/ν^2)))) (s.card+1)
  have k := tail_cost_nonneg hν hg (Nat.succ_pos s.card)
  have h := anchored_weight_bound hν hg (Nat.succ_pos s.card) s x e hx labels loc fixed free
    (W:=fun p z => ((jointCumulant (gibbs n M ν g ε) (F p z) s-
      jointCumulant (referenceGibbs U) (F p z) s : ℝ) : ℂ))
    (mul_nonneg he (mul_nonneg b k)) (fun p z => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact endpoint_difference hν hg he hs hd s hx (loc p z) (F p z) (hf p z))
  unfold summedRankCost
  rw [Nat.add_sub_cancel,show tailCost ν g (s.card+1)^s.card=
    tailCost ν g (s.card+1)*tailCost ν g (s.card+1)^(s.card-1) by
      rw [←pow_succ',Nat.sub_add_cancel r]]
  simpa only [mul_assoc] using h

end
end EulerSum
end SlabHeat3D
