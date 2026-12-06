import SlabHeat3D.SlabStiffnessRows
import SlabHeat3D.ForcedPropagator

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "K" => hartreeMatrix ν g 0 (0 : Conf)
local notation "W" => Set.Icc (0:ℝ)

private theorem left_minimum {f : ℝ → ℝ} {T t v : ℝ} (ht : 0<t) (hb : t≤T)
    (hd : HasDerivWithinAt f v (W T) t) (hm : ∀ s ∈ W T,f t≤f s) : v≤0 := by
  have h : 𝓝[<] t ≤ 𝓝[W T \ {t}] t := nhdsWithin_le_of_mem
    (mem_of_superset (Ico_mem_nhdsLT ht) fun s hs => ⟨⟨hs.1,hs.2.le.trans hb⟩,hs.2.ne⟩)
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left h)
  filter_upwards [Ico_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm s ⟨hs.1,hs.2.le.trans hb⟩))
    (sub_nonpos.mpr hs.2.le)

theorem slab_minimum_test {T : ℝ} (u du : ℝ → Conf)
    (init : ∀ i,0≤u 0 i)
    (diff : ∀ t ∈ W T,∀ i,HasDerivWithinAt (fun s => u s i) (du t i) (W T) t)
    (strict : ∀ t ∈ W T,∀ i,u t i<0 → (∀ k,u t i≤u t k) → 0<du t i)
    {s : ℝ} (hs : s ∈ W T) (j : I) : 0≤u s j := by
  choose b hb mb using fun i => isCompact_Icc.exists_isMinOn
    (show (W T).Nonempty from ⟨s,hs⟩)
    (show ContinuousOn (fun t => u t i) (W T) from fun t ht => (diff t ht i).continuousWithinAt)
  obtain ⟨i,_,mi⟩ := Finset.univ.exists_min_image (fun k => u (b k) k) Finset.univ_nonempty
  have m (k : I) (t : ℝ) (ht : t ∈ W T) : u (b i) i≤u t k :=
    (mi k (Finset.mem_univ _)).trans (mb k ht)
  by_contra! hn
  have a := (m j s hs).trans_lt hn
  have pos : 0<b i := (hb i).1.lt_of_ne (by
    intro e
    rw [←e] at a
    exact (init i).not_gt a)
  have d := left_minimum pos (hb i).2 (diff _ (hb i) i) (fun t ht => m i t ht)
  exact (strict _ (hb i) i a (fun l => m l _ (hb i))).not_ge d

include hν hg in
/-- R7 §2. At a negative space-time minimum the pinning forces a
strictly positive time derivative, including at the final time. -/
theorem slab_parabolic_nonneg {T : ℝ} (u du : ℝ → Conf)
    (init : ∀ i,0≤u 0 i)
    (diff : ∀ t ∈ W T,∀ i,HasDerivWithinAt (fun s => u s i) (du t i) (W T) t)
    (ineq : ∀ t ∈ W T,∀ i,u t i<0 → -(K *ᵥ u t) i≤du t i)
    {s : ℝ} (hs : s ∈ W T) (j : I) : 0≤u s j := by
  apply slab_minimum_test u du init diff _ hs j
  intro t ht i a hm
  have k := open_hartree_minimum ν g 0 hg 0 (u t) i hm
  simp only [mul_zero,zero_mul,add_zero] at k
  exact (neg_pos.mpr (k.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_pos hν) a))).trans_le
    (ineq t ht i a)

include hν hg in
theorem slab_parabolic_compare {T : ℝ} (u v du dv : ℝ → Conf)
    (init : ∀ i,u 0 i≤v 0 i)
    (hu : ∀ t ∈ W T,∀ i,HasDerivWithinAt (fun s => u s i) (du t i) (W T) t)
    (hv : ∀ t ∈ W T,∀ i,HasDerivWithinAt (fun s => v s i) (dv t i) (W T) t)
    (ineq : ∀ t ∈ W T,∀ i,v t i<u t i →
      du t i+(K *ᵥ u t) i≤dv t i+(K *ᵥ v t) i)
    {s : ℝ} (hs : s ∈ W T) (j : I) : u s j≤v s j := by
  apply sub_nonneg.mp
  apply slab_parabolic_nonneg hν hg (fun t => v t-u t) (fun t => dv t-du t)
    (fun i => sub_nonneg.mpr (init i)) (fun t ht i => (hv t ht i).sub (hu t ht i)) _ hs j
  intro t ht i hn
  change -(K *ᵥ (v t-u t)) i≤(dv t-du t) i
  change v t i-u t i<0 at hn
  rw [sub_eq_add_neg (v t),mulVec_add,mulVec_neg,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
  linarith only [ineq t ht i (sub_neg.mp hn)]

end
end SlabHeat3D
