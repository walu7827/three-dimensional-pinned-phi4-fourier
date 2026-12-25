import SlabHeat3D.M4LevelSplit
import SlabHeat3D.M4QDiag

/-!
# M4: the diagonal reading of le:gr-identities line 4

growing.tex, le:gr-identities, fourth line: `n(𝖫_{jj}-𝖢_j)Z=nε𝖯_jZ+6b_0(K_q)_{[j]}Z`.
With the true Gram operator `E`, the diagonal part `n[⟨h,E𝖢Z⟩-⟨h,EQZ⟩]` of a level
(`level_split`) equals `-3nε⟨h,E𝖯Z⟩-nε²⟨h,E𝖬Z⟩` up to `n√(∑h²)(1+εr)` times the coefficient
length of the second-order error `QK-𝖢K-3ε𝖯K-ε²𝖬K` that `diag_q` bounds (`diag_read`).
The harmonic action of the complexified level is the complexified `𝖢Z` (`symC_cSum`), and the
selected drift and the mass shift of a symmetric tensor are symmetric (`mass_symmetric`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix Tensor EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

section gen
variable {ν g ε : ℝ}

omit [NeZero M] in
theorem re_comb {ι : Type*} [Fintype ι] (h : ι → ℝ) (a b c d : ι → ℂ) (α β : ℝ) :
    (∑ t,h t*((a+(α:ℂ) • b+(β:ℂ) • c+d) t).re)=
      (∑ t,h t*(a t).re)+α*(∑ t,h t*(b t).re)+β*(∑ t,h t*(c t).re)+∑ t,h t*(d t).re := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,mul_add,
    sum_add_distrib,mul_sum]
  congr 1; congr 1; congr 1
  all_goals exact sum_congr rfl fun _ _ => by ring

/-- **The diagonal reading**: with `e=QK-y_h-3εy_s-ε²y_m`,
`|⟨h,Ey_h⟩-⟨h,EQK⟩+3ε⟨h,Ey_s⟩+ε²⟨h,Ey_m⟩|≤√(∑h²)(1+εr)|e|`. -/
theorem diag_read {k : ℕ} {W : Matrix I I ℝ} {r : ℝ}
    {O : symmetricTensors J (k+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate W ν g ε r O E Q) (h : (Fin (k+1) → J) → ℝ)
    (K yh ys ym : symmetricTensors J (k+1)) :
    |(∑ t,h t*((E yh).val t).re)-(∑ t,h t*((E (Q K)).val t).re)+3*ε*(∑ t,h t*((E ys).val t).re)+
        ε^2*(∑ t,h t*((E ym).val t).re)| ≤
      Real.sqrt (∑ t,h t^2)*((1+ε*r)*cLength ((Q K).val-yh.val-((3*ε:ℝ):ℂ) • ys.val-((ε^2:ℝ):ℂ) • ym.val)) := by
  set e : symmetricTensors J (k+1) := Q K-yh-((3*ε:ℝ):ℂ) • ys-((ε^2:ℝ):ℂ) • ym
  have hq : Q K=yh+((3*ε:ℝ):ℂ) • ys+((ε^2:ℝ):ℂ) • ym+e := by simp only [e]; abel
  have hE : (E (Q K)).val=(E yh).val+((3*ε:ℝ):ℂ) • (E ys).val+((ε^2:ℝ):ℂ) • (E ym).val+(E e).val := by
    rw [hq]; simp only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower]
  rw [hE,re_comb]
  have eq : (∑ t,h t*((E yh).val t).re)-((∑ t,h t*((E yh).val t).re)+3*ε*(∑ t,h t*((E ys).val t).re)+
      ε^2*(∑ t,h t*((E ym).val t).re)+∑ t,h t*((E e).val t).re)+3*ε*(∑ t,h t*((E ys).val t).re)+
      ε^2*(∑ t,h t*((E ym).val t).re)=-∑ t,h t*((E e).val t).re := by ring
  rw [eq,abs_neg]
  refine (EulerSum.re_pair_le h _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have split : (E e).val=e.val+((E e).val-e.val) := by abel
  rw [split]
  refine (coeff_add _ _).trans ?_
  have := hD.near e
  have ev : e.val=(Q K).val-yh.val-((3*ε:ℝ):ℂ) • ys.val-((ε^2:ℝ):ℂ) • ym.val := rfl
  rw [← ev]; nlinarith

end gen

section slab
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)

theorem leg194_perm {k : ℕ} (A : Matrix J J ℝ) (p : Equiv.Perm (Fin k)) (h : Fin k)
    {K : (Fin k → J) → ℂ} (hk : ∀ q t,K (slotPerm q t)=K t) (a : Fin k → J) :
    leg194 A h K (slotPerm p a)=leg194 A (p h) K a := by
  apply sum_congr rfl; intro r _
  have e : Function.update (slotPerm p a) h r=slotPerm p (Function.update a (p h) r) := by
    funext j
    change Function.update (slotPerm p a) h r j=Function.update a (p h) r (p j)
    by_cases eq : j=h
    · subst j; simp
    rw [Function.update_of_ne eq,Function.update_of_ne (p.injective.ne eq)]
    rfl
  rw [e,hk]; rfl

/-- The mass shift of a symmetric tensor is symmetric. -/
theorem mass_symmetric {k : ℕ} (Dm : Matrix J J ℝ) (B : Matrix I I ℝ) {K : (Fin (k+1) → J) → ℂ}
    (hk : ∀ q t,K (slotPerm q t)=K t) (p : Equiv.Perm (Fin (k+1))) (a : Fin (k+1) → J) :
    massShift194 Dm B K (slotPerm p a)=massShift194 Dm B K a := by
  unfold massShift194
  simp only [Pi.neg_apply,Finset.sum_apply]
  congr 1
  simp only [leg194_perm _ p _ hk]
  exact Equiv.sum_comp p (fun h => leg194 (Dm*(energyDriftMatrix B)ᵀ) h K a)

/-- **The harmonic action of the complexified level is the complexified `𝖢Z`.** -/
theorem symC_cSum {k : ℕ} (Z : Ten J (k+1)) (hZ : SlotSymmetric Z.ofLp)
    (hCZ : SlotSymmetric (cSum (j:=k+1) (D)ᵀ Z).ofLp) :
    (symC _ hCZ).val=harmonicAction (U) (symC _ hZ).val := by
  funext a
  simp only [symC,cSlots,harmonicAction]
  simp only [cSum,ContinuousLinearMap.coe_sum',Finset.sum_apply,WithLp.ofLp_sum,Complex.ofReal_sum]
  exact (sum_congr rfl fun h _ => driftLeg_ten (U) h Z a).symm

end slab

end
end SlabHeat3D
