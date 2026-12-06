import SlabHeat3D.SixthBlocks
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "G" => gibbs n M ν 1 ε
local notation "Ph" => Phase n M
open Matrix

include p a in
/-- Any of the four distinct labels may read the last coordinate. The
other three read the same position, even when the last site agrees. -/
theorem triple149 {α : Type*} [DecidableEq α] {b : Finset α} (four : b.card=4)
    {r : α} (hr : r ∈ b) (F : α → Ph →L[ℝ] ℝ) (l : S)
    (same : ∀ i ∈ b,i≠r → ∀ x,F i x=x.1 l) :
    jointCumulant G (fun i x => F i x) b=
      (∫ x,x.1 l^3*F r x ∂G)-
      3*(∫ x,x.1 l*x.1 l ∂G)*(∫ x,x.1 l*F r x ∂G) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  let m := labelMoment G (fun i x => F i x)
  have h (t : Finset α) (u : t ⊆ b) (v : r ∉ t) (x : Ph) :
      (∏ i ∈ t,F i x)=x.1 l^t.card :=
    prod_eq_pow_card fun i hi => same i (u hi) (by rintro rfl; contradiction) x
  have w (t : Finset α) (u : t ⊆ b) (v : r ∈ t) :
      m t=∫ x,x.1 l^(t.card-1)*F r x ∂G := by
    apply integral_congr_ae
    filter_upwards with x
    exact (prod_erase_mul t (fun i => F i x) v).symm.trans (by
      rw [h _ ((erase_subset _ _).trans u) (notMem_erase _ _),card_erase_of_mem v])
  let d := (b.powersetCard 2).filter (r ∈ ·)
  have count : d.card=3 := by
    have e : d=(b.erase r).image (fun i => ({r,i} : Finset α)) := by
      ext t
      constructor
      · intro ht
        obtain ⟨ht,v⟩ := mem_filter.mp ht
        obtain ⟨u,k⟩ := mem_powersetCard.mp ht
        obtain ⟨i,f⟩ := card_eq_one.mp (show (t.erase r).card=1 by rw [card_erase_of_mem v,k])
        have z : i ∈ t.erase r := by simp [f]
        exact mem_image.mpr ⟨i,mem_erase.mpr ⟨(mem_erase.mp z).1,u (mem_erase.mp z).2⟩,
          by rw [←f,insert_erase v]⟩
      · intro ht
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        obtain ⟨ne,mem⟩ := mem_erase.mp hi
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hr (singleton_subset_iff.mpr mem),by simp [Ne.symm ne]⟩,by simp⟩
    rw [e,card_image_of_injOn,card_erase_of_mem hr,four]
    · intro i hi j _ eq
      change ({r,i} : Finset α)={r,j} at eq
      have v : i ∈ ({r,j} : Finset α) := by rw [←eq]; simp
      exact (mem_singleton.mp ((mem_insert.mp v).resolve_left (mem_erase.mp hi).1))
  have z := ratio148_four (r:=m) (by simp [m,labelMoment]) (gibbs_linear_odd F)
    (d:=m) (fun _ _ => rfl) four hr
  have q : double148 m b r=
      3*(∫ x,x.1 l*x.1 l ∂G)*(∫ x,x.1 l*F r x ∂G) := by
    unfold double148
    rw [sum_congr (s₂:=d) (g:=fun _ => (∫ x,x.1 l*F r x ∂G)*(∫ x,x.1 l*x.1 l ∂G)) rfl,
      sum_const,count]
    · simp only [nsmul_eq_mul,Nat.cast_ofNat]; ring
    intro t ht
    obtain ⟨ht,v⟩ := mem_filter.mp ht
    obtain ⟨u,k⟩ := mem_powersetCard.mp ht
    rw [w t u v,k,show 2-1=(1:ℕ) from rfl]
    simp only [pow_one]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact (h _ sdiff_subset (by simp [v]) x).trans (by rw [card_sdiff_of_subset u,four,k]; ring)
  rw [w b (Finset.Subset.refl _) hr,four,q] at z
  exact eq_sub_of_add_eq z.symm

end
end SlabHeat3D.EulerSum
