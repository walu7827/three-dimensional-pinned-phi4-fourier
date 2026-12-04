import SlabHeat3D.TransverseSlabModes
namespace SlabHeat3D
open Matrix Complex
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

private theorem mode_deriv (q : ℝ → Field n M) (z : Field n M) (t : ℝ)
    (hd : ∀ i,HasDerivAt (fun s => q s i) (z i) t) (k : Face M) (l : Fin (n+1)) :
    HasDerivAt (fun s => faceFourier k (q s) l) (faceFourier k z l) t := by
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun a _ =>
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd (l,a))).const_mul (faceCharacter k a)))

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "H₀" => physicalHartree n M hν hg hε hs

/-- Actual damped free-end normal equation in a fixed transverse Fourier mode.
Only the two normal faces contribute to friction. -/
theorem physical_transverse_mode_evolution (x : Phase n M) (k : Face M) (l : Fin (n+1)) (t : ℝ) :
    let f := fun s => hartreeState U U⁻¹ s x
    let Q := fun s => faceFourier k (f s).1
    let P := fun s => faceFourier k (f s).2
    let mass : ℝ := ν^2+3*ε*hartreeProfile n M hν hg hε hs (l,0)
    HasDerivAt (fun s => Q s l) (P t l) t ∧
      HasDerivAt (fun s => P s l)
        (-((mass:ℂ)*Q t l+(g:ℂ)*(freeNormal (Q t) l+transverseSymbol k*Q t l))-
          (friction (l,(0:Face M)):ℂ)*P t l) t := by
  intro f Q P mass
  let z := fun i : I => -(H₀ *ᵥ (f t).1) i-friction i*(f t).2 i
  have h := physical_hartree_state_derivative hν hg hε hs x t
  have qd : HasDerivAt (fun s => (f s).1) (f t).2 t :=
    (ContinuousLinearMap.fst ℝ (Field n M) (Field n M)).hasFDerivAt.comp_hasDerivAt t h
  have pd : HasDerivAt (fun s => (f s).2) z t :=
    (ContinuousLinearMap.snd ℝ (Field n M) (Field n M)).hasFDerivAt.comp_hasDerivAt t h
  refine ⟨mode_deriv _ _ _ (hasDerivAt_pi.mp qd) k l,?_⟩
  have d := mode_deriv _ _ _ (hasDerivAt_pi.mp pd) k l
  have e : faceFourier k z l= -faceFourier k (H₀ *ᵥ (f t).1) l-
      (friction (l,(0:Face M)):ℂ)*P t l := by
    unfold faceFourier complexLayerPair P
    change (∑ a,faceCharacter k a*((-(H₀ *ᵥ (f t).1) (l,a)-friction (l,(0:Face M))*(f t).2 (l,a):ℝ):ℂ))=_
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    congr 1; change (∑ a,faceCharacter k a*((friction (l,(0:Face M)):ℂ)*((f t).2 (l,a):ℂ)))=_
    unfold faceFourier complexLayerPair; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [e,physical_transverse_stiffness hν hg hε hs] at d; exact d

end
end SlabHeat3D
