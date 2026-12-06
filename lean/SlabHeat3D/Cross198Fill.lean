import SlabHeat3D.Cross198Slope
import SlabHeat3D.Cross198Layout
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "ρ" => referenceGibbs U
local notation "X" => ComplexSlots J 6

def pack198 {E : Type*} (u d : Fin 3 → E) : Fin 6 → E :=
  slotCons (u 0) (slotCons (u 1) (slotCons (u 2) d))

omit [NeZero M] in
theorem filled198 (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a)
    (t : Pick198 3) (u d : Fin 3 → J) : K (fill198 t u d)=K (pack198 u d) := by
  let q := (layout198 t).symm.trans (labels197 3)
  have e : fill198 t u d=slotPerm q (pack198 u d) := by
    funext i
    obtain ⟨j,rfl⟩ := (layout198 t).surjective i
    change Sum.elim u d ((layout198 t).symm (layout198 t j))=
      pack198 u d (labels197 3 ((layout198 t).symm (layout198 t j)))
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl j => fin_cases j <;> rfl
    | inr j => fin_cases j <;> rfl
  rw [e,hk]

theorem harmonic_pack198 (K : X) (hk : ∀ σ a,K (slotPerm σ a)=K a)
    (a u : Fin 3 → J) :
    (∑ d,(energyAppellGram U ρ a d:ℂ)*K (pack198 u d))=6*K (pack198 u a) := by
  have part (f : ℂ → ℝ) : SlotSymmetric (fun d => f (K (pack198 u d))) := by
    have q : SlotSymmetric (fun d => f (K d)) := fun σ b => congrArg f (hk σ b)
    exact slot_slice_symmetric (slot_slice_symmetric (slot_slice_symmetric q (u 0)) (u 1)) (u 2)
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.re_ofNat,
      Complex.im_ofNat,zero_mul,sub_zero,show ((3:ℕ).factorial:ℝ)=6 by norm_num [Nat.factorial]]
      using harmonic_factorial_row p hg he hs a _ (part Complex.re)
  · simpa only [Complex.im_sum,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,Complex.re_ofNat,
      Complex.im_ofNat,zero_mul,add_zero,show ((3:ℕ).factorial:ℝ)=6 by norm_num [Nat.factorial]]
      using harmonic_factorial_row p hg he hs a _ (part Complex.im)

theorem entry_fill198 (s : Pick198 1) (t : Pick198 3) (a : Fin 4 → J) (u d : Fin 3 → J) :
    entry198 p hg he hs a (fill198 t u d) s.val t.val=
      energyAppellGram U ρ (a ∘ remain198 s) d*
      ((-6:ℝ)*∑ i : I,energyPositionRow U⁻¹ i (a (layout198 s (.inl 0)))*
        ∏ r,energyPositionRow U⁻¹ i (u r)) := by
  have e (r : Fin 3) : fill198 t u d (layout198 t (.inl r))=u r := by
    simp [fill198]
  simp only [entry198,product198 s,product198 t,Fintype.prod_unique,e]
  congr 1
  unfold energyAppellGram
  apply integral_congr_ae
  filter_upwards with x
  rw [outside_appell198 p hg he hs s,outside_appell198 p hg he hs t,fill_rest198]

end
end SlabHeat3D.EulerSum
