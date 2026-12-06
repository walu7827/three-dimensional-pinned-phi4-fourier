import SlabHeat3D.TwoLegContraction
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

theorem sum_chosen_pairs (f : Finset (Fin k) → ℝ) :
    (∑ s ∈ Pairs,f s)=∑ s : LegPair k,f s.val :=
  (sum_attach _ _).symm

theorem chosen_pair_factor (s : LegPair k) :
    (Fintype.card (LegPair k):ℝ)*((-6:ℝ)*(k-2).factorial)/(k.factorial:ℝ)= -3 := by
  have le : 2≤k := by
    have e := card_le_univ s.val
    rw [leg_pair_card,Fintype.card_fin] at e
    exact e
  have h : Fintype.card (LegPair k)=k.choose 2 := by
    simp [LegPair]
  have e : (k.choose 2:ℝ)*(2:ℕ).factorial*(k-2).factorial=k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  norm_num [Nat.factorial] at e
  rw [h,div_eq_iff (by positivity : (k.factorial:ℝ)≠0)]
  linarith

theorem two_leg_real_slope (K : SlotArray J k) (hk : SlotSymmetric K) (a : Fin k → J) :
    (∑ d,(ε*degreeFirst U v ρ (Q a) (Q d))*K d)=
      (ε*(-3))*∑ s : LegPair k,twoLegReal U⁻¹ s K a := by
  simp_rw [two_pair_slope,mul_assoc ε,div_mul_eq_mul_div,←mul_sum,←sum_div]
  simp_rw [sum_chosen_pairs,sum_mul]
  rw [sum_comm]
  congr 1
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  simp_rw [two_pair_row hν hg he hs _ _ a K hk]
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,←div_mul_eq_mul_div,chosen_pair_factor s]

theorem two_leg_complex_slope (K : (Fin k → J) → ℂ)
    (hk : ∀ p t,K (slotPerm p t)=K t) (a : Fin k → J) :
    (∑ d,((ε*degreeFirst U v ρ (Q a) (Q d):ℝ):ℂ)*K d)=
      ((ε*(-3):ℝ):ℂ)*∑ s : LegPair k,twoLegAction U⁻¹ s K a := by
  apply Complex.ext
  · simp only [twoLegAction,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact two_leg_real_slope hν hg he hs (fun d => (K d).re)
      (fun p t => congrArg Complex.re (hk p t)) a
  · simp only [twoLegAction,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
    exact two_leg_real_slope hν hg he hs (fun d => (K d).im)
      (fun p t => congrArg Complex.im (hk p t)) a

end
end SlabHeat3D
