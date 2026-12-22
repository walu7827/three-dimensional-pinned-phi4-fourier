import SlabHeat3D.M4SlotPerm
import SlabHeat3D.M4ReadTwoSlab

/-!
# M4: an insertion meeting the reading, le:gr-read (ii) in any position

growing.tex, proof of le:gr-read (ii): "if `I∩J≠∅` then
`‖D_IV^{(I)}(t)E_J‖≤Cϱ(t)`". The slab cases `slab_gr_read_two_a/c/e` have the
overlapping slots first; relabelling the reading (`read3_perm_sq`,
`u3_perm`) and the insertion (`insJ_perm`) reduces every overlap to them.
With equal-site position columns on `J`,
`∑_q(D_IU(t)^{⊗3}E_Jz)_q²≤P⁵(Kϱ(t))²∑_l‖z_l‖²` (`slab_meet_insert`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

theorem fin3_third' (k1 k2 : Fin 3) (h : k1 ≠ k2) : ∃ k3,k1 ≠ k3 ∧ k2 ≠ k3 := by
  revert k1 k2; decide

theorem fin3_other (a : Fin 3) : ∃ b c : Fin 3,a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  revert a; decide

/-- A permutation of `Fin 3` from three distinct values. -/
def perm3 (a b c : Fin 3) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![a,b,c] (Finite.injective_iff_bijective.mp (by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]))

@[simp] theorem perm3_0 (a b c : Fin 3) (h) : perm3 a b c h 0=a := rfl
@[simp] theorem perm3_1 (a b c : Fin 3) (h) : perm3 a b c h 1=b := rfl
@[simp] theorem perm3_2 (a b c : Fin 3) (h) : perm3 a b c h 2=c := rfl

/-- The common bound of the three cases. -/
def meetC (ν C t : ℝ) : ℝ := physRowConst ν^5*(EulerSum.mixedCost44 ν C*markDecay t)^2

variable {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (sJ : Fin 3 → Fin j) (hsJ : Injective sJ)
  (d : SlabCoord (Site n M)) {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
  (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs)
    (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
  (p : Fin 3 → Bool) (τ : Fin 3 → Site n M → Option (Site n M)) (hτ : ∀ k,OptInj (τ k))
  (z : Site n M → Ten (SlabCoord (Site n M)) j)


/-- Reading the relabelled tensors. -/
theorem read_relabel (π : Equiv.Perm (Fin 3)) (X : Ten J j) :
    ∑ q,read3 sl hsl (fun k i => offCol U (p k) (τ k) i) (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) X) q^2=
      ∑ q,read3 (sl ∘ π) (perm_inj sl hsl π) (fun k i => offCol U (p (π k)) (τ (π k)) i)
        (u3 (sl ∘ π) (flowMat (energyDriftMatrix U)ᵀ t) X) q^2 := by
  rw [u3_perm sl hsl π]
  exact (read3_perm_sq sl hsl π (fun k i => offCol U (p k) (τ k) i) _).symm

theorem pos_row : (fun l => energyPositionRow U⁻¹ l)=fun l => siteReadingRow U⁻¹ false l := by
  funext l; rw [position_site_row]

include hsJ hc ht decay hτ in
/-- **One overlapping slot.** -/
theorem meet_one {a b c : Fin 3} (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c) {k1 : Fin 3} (ha : sJ a=sl k1)
    (hb : sJ b ∉ Set.range sl) (hc' : sJ c ∉ Set.range sl) :
    ∑ q,read3 sl hsl (fun k i => offCol U (p k) (τ k) i) (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (insJ sJ d (fun _ l => energyPositionRow U⁻¹ l) z)) q^2 ≤
      meetC ν C t*∑ l,‖z l‖^2 := by
  obtain ⟨k2,k3,hk⟩ := fin3_other k1
  set πI := perm3 k1 k2 k3 hk
  set πJ := perm3 a b c habc
  rw [read_relabel hν hε hs sl hsl p τ πI,← insJ_perm sJ hsJ πJ,insJ_rev _ (perm_inj sJ hsJ πJ)]
  have hr : Set.range (sl ∘ πI)=Set.range sl := Set.ext fun r => mem_range_perm sl πI r
  have e0 : (sJ ∘ πJ) 0=(sl ∘ πI) 0 := by simp [πI,πJ,ha]
  rw [e0]
  have h1 : (sJ ∘ πJ) 1 ∉ Set.range (sl ∘ πI) := by rw [hr]; simpa [πJ] using hb
  have h2 : (sJ ∘ πJ) 2 ∉ Set.range (sl ∘ πI) := by rw [hr]; simpa [πJ] using hc'
  have := slab_gr_read_two_a hν hε hs (sl ∘ πI) (perm_inj sl hsl πI) d h1 h2 hc ht decay (p ∘ πI) (τ ∘ πI)
    (fun k => hτ (πI k)) (fun _ => false) z
  simp only [← pos_row] at this
  refine this.trans (le_of_eq ?_)
  simp only [meetC]; ring

include hsJ hc ht decay hτ in
/-- **Two overlapping slots.** -/
theorem meet_two {a b c : Fin 3} (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c) {k1 k2 k3 : Fin 3} (hk : k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3)
    (ha : sJ a=sl k1) (hb : sJ b=sl k2) (hc' : sJ c ∉ Set.range sl) :
    ∑ q,read3 sl hsl (fun k i => offCol U (p k) (τ k) i) (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (insJ sJ d (fun _ l => energyPositionRow U⁻¹ l) z)) q^2 ≤
      meetC ν C t*∑ l,‖z l‖^2 := by
  set πI := perm3 k1 k2 k3 hk
  set πJ := perm3 a b c habc
  rw [read_relabel hν hε hs sl hsl p τ πI,← insJ_perm sJ hsJ πJ,insJ_rev _ (perm_inj sJ hsJ πJ)]
  have hr : Set.range (sl ∘ πI)=Set.range sl := Set.ext fun r => mem_range_perm sl πI r
  have e0 : (sJ ∘ πJ) 0=(sl ∘ πI) 0 := by simp [πI,πJ,ha]
  have e1 : (sJ ∘ πJ) 1=(sl ∘ πI) 1 := by simp [πI,πJ,hb]
  rw [e0,e1]
  have h2 : (sJ ∘ πJ) 2 ∉ Set.range (sl ∘ πI) := by rw [hr]; simpa [πJ] using hc'
  have := slab_gr_read_two_c hν hε hs (sl ∘ πI) (perm_inj sl hsl πI) d h2 hc ht decay (p ∘ πI) (τ ∘ πI)
    (fun k => hτ (πI k)) (fun _ => false) z
  simp only [← pos_row] at this
  refine this.trans ?_
  have hP := one_le_physRowConst ν
  have hS : 0 ≤ ∑ l,‖z l‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ (EulerSum.mixedCost44 ν C*markDecay t)^2 := sq_nonneg _
  have e : physRowConst ν*((EulerSum.mixedCost44 ν C*markDecay t)*(physRowConst ν))^2*(physRowConst ν*1^2)=
      physRowConst ν^4*(EulerSum.mixedCost44 ν C*markDecay t)^2 := by ring
  rw [e,meetC]
  have : physRowConst ν^4 ≤ physRowConst ν^5 := pow_le_pow_right₀ hP (by norm_num)
  gcongr

include hsJ hc ht decay hτ in
/-- **Three overlapping slots** (`J=I` as sets). -/
theorem meet_three {k1 k2 k3 : Fin 3} (hk : k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3)
    (h0 : sJ 0=sl k1) (h1 : sJ 1=sl k2) (h2 : sJ 2=sl k3) :
    ∑ q,read3 sl hsl (fun k i => offCol U (p k) (τ k) i) (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (insJ sJ d (fun _ l => energyPositionRow U⁻¹ l) z)) q^2 ≤
      meetC ν C t*∑ l,‖z l‖^2 := by
  set π := perm3 k1 k2 k3 hk
  have hJ : sJ=sl ∘ π := by
    funext k; fin_cases k
    · simpa [π] using h0
    · simpa [π] using h1
    · simpa [π] using h2
  rw [hJ,insJ_perm sl hsl π,insJ_rev sl hsl]
  have := slab_gr_read_two_e hν hε hs sl hsl d hc ht decay p τ hτ (fun _ => false) z
  simp only [← pos_row] at this
  refine this.trans ?_
  have hP := one_le_physRowConst ν
  have hS : 0 ≤ ∑ l,‖z l‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have e : (EulerSum.mixedCost44 ν C*markDecay t)*(physRowConst ν*physRowConst ν)*
      ((EulerSum.mixedCost44 ν C*markDecay t)*(physRowConst ν*physRowConst ν))=
      physRowConst ν^4*(EulerSum.mixedCost44 ν C*markDecay t)^2 := by ring
  rw [e,meetC]
  have : physRowConst ν^4 ≤ physRowConst ν^5 := pow_le_pow_right₀ hP (by norm_num)
  gcongr

include hsJ hc ht decay hτ in
/-- **An insertion meeting the reading**, in any position. -/
theorem slab_meet_insert (hmeet : ∃ k,sJ k ∈ Set.range sl) :
    ∑ q,read3 sl hsl (fun k i => offCol U (p k) (τ k) i) (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (insJ sJ d (fun _ l => energyPositionRow U⁻¹ l) z)) q^2 ≤
      meetC ν C t*∑ l,‖z l‖^2 := by
  have ne : ∀ {a b k1 k2 : Fin 3},a ≠ b → sJ a=sl k1 → sJ b=sl k2 → k1 ≠ k2 := by
    intro a b k1 k2 hab ha hb hk; subst hk; exact hab (hsJ (ha.trans hb.symm))
  by_cases m0 : sJ 0 ∈ Set.range sl <;> by_cases m1 : sJ 1 ∈ Set.range sl <;>
    by_cases m2 : sJ 2 ∈ Set.range sl
  · obtain ⟨k1,h0⟩ := m0; obtain ⟨k2,h1⟩ := m1; obtain ⟨k3,h2⟩ := m2
    exact meet_three hν hε hs sl hsl sJ hsJ d hc ht decay p τ hτ z
      ⟨ne (by decide) h0.symm h1.symm,ne (by decide) h0.symm h2.symm,ne (by decide) h1.symm h2.symm⟩
      h0.symm h1.symm h2.symm
  · obtain ⟨k1,h0⟩ := m0; obtain ⟨k2,h1⟩ := m1
    obtain ⟨k3,hk⟩ : ∃ k3,k1 ≠ k3 ∧ k2 ≠ k3 := by
      exact fin3_third' k1 k2 (ne (by decide : (0:Fin 3) ≠ 1) h0.symm h1.symm)
    exact meet_two hν hε hs sl hsl sJ hsJ d hc ht decay p τ hτ z (by decide)
      ⟨ne (by decide) h0.symm h1.symm,hk.1,hk.2⟩ h0.symm h1.symm m2
  · obtain ⟨k1,h0⟩ := m0; obtain ⟨k2,h2⟩ := m2
    obtain ⟨k3,hk⟩ : ∃ k3,k1 ≠ k3 ∧ k2 ≠ k3 := by
      exact fin3_third' k1 k2 (ne (by decide : (0:Fin 3) ≠ 2) h0.symm h2.symm)
    exact meet_two hν hε hs sl hsl sJ hsJ d hc ht decay p τ hτ z (a:=0) (b:=2) (c:=1) (by decide)
      ⟨ne (by decide) h0.symm h2.symm,hk.1,hk.2⟩ h0.symm h2.symm m1
  · obtain ⟨k1,h0⟩ := m0
    exact meet_one hν hε hs sl hsl sJ hsJ d hc ht decay p τ hτ z (a:=0) (b:=1) (c:=2) (by decide) h0.symm m1 m2
  · obtain ⟨k1,h1⟩ := m1; obtain ⟨k2,h2⟩ := m2
    obtain ⟨k3,hk⟩ : ∃ k3,k1 ≠ k3 ∧ k2 ≠ k3 := by
      exact fin3_third' k1 k2 (ne (by decide : (1:Fin 3) ≠ 2) h1.symm h2.symm)
    exact meet_two hν hε hs sl hsl sJ hsJ d hc ht decay p τ hτ z (a:=1) (b:=2) (c:=0) (by decide)
      ⟨ne (by decide) h1.symm h2.symm,hk.1,hk.2⟩ h1.symm h2.symm m0
  · obtain ⟨k1,h1⟩ := m1
    exact meet_one hν hε hs sl hsl sJ hsJ d hc ht decay p τ hτ z (a:=1) (b:=0) (c:=2) (by decide) h1.symm m0 m2
  · obtain ⟨k1,h2⟩ := m2
    exact meet_one hν hε hs sl hsl sJ hsJ d hc ht decay p τ hτ z (a:=2) (b:=0) (c:=1) (by decide) h2.symm m0 m1
  · exfalso; obtain ⟨k,hk⟩ := hmeet
    fin_cases k
    · exact m0 hk
    · exact m1 hk
    · exact m2 hk

end

end SlabHeat3D
