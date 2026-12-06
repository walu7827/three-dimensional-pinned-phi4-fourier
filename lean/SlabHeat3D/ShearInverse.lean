import SlabHeat3D.PlaneDifference
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Filter

def shearMap (A B C : AngularPoint → ℝ) (p : AngularPoint) : AngularPoint :=
  (p.1,p.2.1,(p.2.2.1+B p*p.2.2.2)*A p,p.2.2.2*C p)

variable {b : Control} {A B C : AngularPoint → ℝ}

theorem shear_injective (a : ContDiffAt ℝ ⊤ A (b,0)) (h : ContDiffAt ℝ ⊤ B (b,0))
    (c : ContDiffAt ℝ ⊤ C (b,0)) (na : A (b,0)≠0) (nc : C (b,0)≠0) :
    Function.Injective (fderiv ℝ (shearMap A B C) (b,0)) := by
  let p : AngularPoint := (b,0)
  have s := (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have x := hasFDerivAt_fst.comp p (hasFDerivAt_snd.comp p s)
  have y := hasFDerivAt_snd.comp p (hasFDerivAt_snd.comp p s)
  have i := (x.add (((h.differentiableAt (by simp)).hasFDerivAt).mul y)).mul
    (a.differentiableAt (by simp)).hasFDerivAt
  have j := y.mul (c.differentiableAt (by simp)).hasFDerivAt
  have f := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((hasFDerivAt_fst.comp p s).prodMk (i.prodMk j))
  let L := fderiv ℝ (shearMap A B C) p
  apply (LinearMap.ker_eq_bot (f := L.toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro r hr
  change fderiv ℝ (shearMap A B C) p r=0 at hr
  erw [f.fderiv] at hr
  simp [p,Prod.ext_iff] at hr
  obtain ⟨u,t,i,j⟩ := hr
  have v : r.2.2.2=0 := j.resolve_left nc
  simp only [v,mul_zero,add_zero] at i
  exact Prod.ext (by simpa [Prod.ext_iff] using u) (Prod.ext t (Prod.ext ((mul_eq_zero.mp i).resolve_left na) v))

theorem shear_inverse (a : ContDiffAt ℝ ⊤ A (b,0)) (h : ContDiffAt ℝ ⊤ B (b,0))
    (c : ContDiffAt ℝ ⊤ C (b,0)) (na : A (b,0)≠0) (nc : C (b,0)≠0) :
    let F := shearMap A B C
    ContDiffAt ℝ ⊤ F (b,0) ∧ F (b,0)=(b,0) ∧
      ∃ G, ContDiffAt ℝ ⊤ G (b,0) ∧ G (b,0)=(b,0) ∧
        (∀ᶠ p in 𝓝 ((b,0) : AngularPoint), G (F p)=p) ∧
        (∀ᶠ p in 𝓝 ((b,0) : AngularPoint), F (G p)=p) := by
  intro F
  have sm : ContDiffAt ℝ ⊤ F (b,0) := by unfold F shearMap; fun_prop
  have eq : F (b,0)=(b,0) := by simp [F,shearMap,Prod.ext_iff]
  let L := fderiv ℝ F (b,0)
  have inj : Function.Injective L := shear_injective a h c na nc
  have sur := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have der : HasFDerivAt F E.toContinuousLinearMap (b,0) :=
    (sm.differentiableAt (by simp)).hasFDerivAt
  have nz : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let G := sm.localInverse der nz
  have center : G (F (b,0))=(b,0) := sm.localInverse_apply_image der nz
  have s : ContDiffAt ℝ ⊤ G (F (b,0)) := sm.to_localInverse der nz
  have r : ∀ᶠ p in 𝓝 (F (b,0)), F (G p)=p :=
    (sm.hasStrictFDerivAt' der nz).eventually_right_inverse
  rw [eq] at center s r
  exact ⟨sm,eq,G,s,center,(sm.hasStrictFDerivAt' der nz).eventually_left_inverse,r⟩
end Dispersion

end
end SlabHeat3D
