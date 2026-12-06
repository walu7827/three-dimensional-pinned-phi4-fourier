import SlabHeat3D.HarmonicFactorial
import SlabHeat3D.DegreeBudget
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

/-- Complex coefficient space of R20 (173), with one symmetric tensor per degree. -/
def symmetricDegrees (X : Type*) (b : ℕ) : Submodule ℂ (DegreeIndex X b → ℂ) where
  carrier := {z | ∀ i : Fin (b+1),∀ p : Equiv.Perm (Fin i.val),∀ t,
    z ⟨i,slotPerm p t⟩=z ⟨i,t⟩}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy i p t
    exact congrArg₂ (· + ·) (hx i p t) (hy i p t)
  smul_mem' := by
    intro c x hx i p t
    exact congrArg (c * ·) (hx i p t)

theorem harmonic_degree_real (y : T → ℝ)
    (hy : ∀ i,SlotSymmetric (fun t => y ⟨i,t⟩)) (a : T) :
    (∑ d,degreeGram U ρ a d*y d)=y a := by
  obtain ⟨i,t⟩ := a
  rw [Fintype.sum_sigma,sum_eq_single i]
  · exact normalized_harmonic_row hν hg he hs t _ (hy i)
  · intro j _ ne
    exact normalized_harmonic_unequal hν hg he hs t _ (hy j) (fun e => ne (Fin.ext e.symm))
  · exact fun h => (h (mem_univ _)).elim

/-- R21 §2 step 4. The harmonic direct sum is the identity on symmetric tensors. -/
theorem harmonic_degree_identity (y : T → ℂ) (hy : y ∈ symmetricDegrees J L) (a : T) :
    (∑ d,(degreeGram U ρ a d:ℂ)*y d)=y a := by
  apply Complex.ext
  · simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact harmonic_degree_real hν hg he hs (fun d => (y d).re)
      (fun i p t => congrArg Complex.re (hy i p t)) a
  · simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact harmonic_degree_real hν hg he hs (fun d => (y d).im)
      (fun i p t => congrArg Complex.im (hy i p t)) a

theorem energy_appell_perm (B : Matrix I I ℝ) (m : Measure Ph) [IsProbabilityMeasure m]
    (p : Equiv.Perm (Fin k)) (a : Fin k → J) (x : Ph) :
    energyAppell B m (slotPerm p a) x=energyAppell B m a x := by
  have e := appell_map m (fun i w => energyChart B w (a i)) p.toEmbedding univ x
  rw [map_univ_equiv] at e
  exact e.symm

theorem normalized_gram_perm (B : Matrix I I ℝ) (m : Measure Ph) [IsProbabilityMeasure m]
    (p : Equiv.Perm (Fin k)) (a : Fin k → J) (d : Fin l → J) :
    normalizedGram B m (slotPerm p a) d=normalizedGram B m a d := by
  simp only [normalizedGram,energyAppellGram,energy_appell_perm]

def symmetricGramMap (B : Matrix I I ℝ) (m : Measure Ph) [IsProbabilityMeasure m] :
    symmetricDegrees J L →ₗ[ℂ] symmetricDegrees J L where
  toFun y := ⟨fun a => ∑ d,(degreeGram B m a d:ℂ)*y.val d, by
    intro i p t
    simp only [degreeGram,normalized_gram_perm]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    funext a
    change (∑ d,(degreeGram B m a d:ℂ)*(x.val d+y.val d))=_
    simp only [mul_add,sum_add_distrib]
    rfl
  map_smul' := by
    intro c y
    apply Subtype.ext
    funext a
    change (∑ d,(degreeGram B m a d:ℂ)*(c*y.val d))=c*∑ d,(degreeGram B m a d:ℂ)*y.val d
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

end
end SlabHeat3D
