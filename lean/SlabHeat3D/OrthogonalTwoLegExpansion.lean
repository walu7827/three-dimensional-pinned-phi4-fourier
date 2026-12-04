import SlabHeat3D.TwoLegFactor
import SlabHeat3D.TwoLegBound
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

local notation "W" => Set.Icc (0:ℝ) 1
local notation "μ" => staticLaw ν g ε v
local notation "Y" => fun (a : J) (x : Ph) => energyChart U x a

local notation "A" => leftLabels (Fin k) (Fin k)
local notation "Q" => topColumns J k
local notation "Pairs" => Finset.powersetCard 2 (univ : Finset (Fin k))

/-- The site vector in D is precisely the row decoding the original
position q_i in energy coordinates. -/
theorem site_vector_position (i : I) (x : Ph) :
    (∑ j,chartEntry U⁻¹ (.inl i) j*energyChart U x j)=x.1 i := by
  have e := energy_linear_expansion U U⁻¹ (physical_energy_root_inverse hν hg he hs).1 (siteLeg i) x
  simp only [site_leg_decode] at e
  rw [site_leg_apply] at e
  exact e

theorem untouched_leg {X : Type*} (s : LegPair k) (b : Fin 2 → X) (a : Fin k → X)
    {j : Fin k} (hj : j ∉ s.val) :
    fillLegs s b (a ∘ restLegs s) j=a j := by
  have h : j ∈ univ.map (restLegs s) := by rw [rest_legs_map]; exact mem_compl.mpr hj
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  exact congrFun (fill_rest s b (a ∘ restLegs s)) i

local notation "X" => Fin (L+1) → J

theorem top_first_two_legs (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) (a : X) :
    (ε:ℂ)*topFirstAction hν hg he hs K a=
      -(3:ℂ)*ε*∑ s : LegPair (L+1),twoLegAction U⁻¹ s K a := by
  have h := two_leg_complex_slope hν hg he hs K hk a
  simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,mul_assoc,←mul_sum] at h
  exact h.trans (by ring)

theorem top_first_identified (hp : 0<ε) (K : X → ℂ)
    (hk : ∀ p t,K (slotPerm p t)=K t) (a : X) :
    topFirstAction hν hg he hs K a=
      -(3:ℂ)*∑ s : LegPair (L+1),twoLegAction U⁻¹ s K a := by
  apply mul_left_cancel₀ (show (ε:ℂ)≠0 by exact_mod_cast hp.ne')
  rw [top_first_two_legs hν hg he hs K hk]
  ring

/-- R20 (174) in the growing-degree range of R21 §2. The same M_j
represents the true orthogonal pairings and satisfies the operator
remainder estimate on every symmetric complex input. Includes ε=0. -/
theorem orthogonal_two_leg_expansion {b : ℕ} {C : ℝ} (hb : L+1≤b)
    (hc : 2*gradeExponent ν g≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ G : (X → ℂ) →ₗ[ℂ] (X → ℂ),
      (∀ K p t,G K (slotPerm p t)=G K t) ∧
      (∀ H K f g',IsGibbsGrade U γ H f → IsGibbsGrade U γ K g' →
        Integrable (fun x => conj (f x)*g' x) γ ∧
        (∫ x,conj (f x)*g' x ∂γ)=((L+1).factorial:ℂ)*∑ a,conj (H a)*G K a) ∧
      ∀ K,(∀ p t,K (slotPerm p t)=K t) →
        (∑ a,‖G K a-K a+3*(ε:ℂ)*∑ s : LegPair (L+1),twoLegAction U⁻¹ s K a‖^2)≤
          (ε^2*Real.exp (C*((b:ℝ)+1)^4))^2*∑ a,‖K a‖^2 := by
  obtain ⟨G,sym,pair,err⟩ := orthogonal_degree_gram (n:=n) (M:=M) hν hg he hs hb hc small
  refine ⟨G,sym,pair,fun K hk => ?_⟩
  have h := (err K hk).2
  simp only [top_first_two_legs hν hg he hs K hk,neg_mul,sub_neg_eq_add] at h
  exact h

end
end SlabHeat3D
