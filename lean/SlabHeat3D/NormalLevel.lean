import SlabHeat3D.FixedBoxReduction
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def levelPath (y e n : Direction) (b : ℝ → ℝ) (t : ℝ) := y+t • e+b t • n

def levelPhase (F : Direction → ℝ) (y e n : Direction) (b : ℝ → ℝ) (t : ℝ) :=
  F (levelPath y e n b t)-dir F n y*b t

structure NormalLevel (F : Direction → ℝ) (y e n : Direction) (b : ℝ → ℝ) : Prop where
  zero : b 0=0
  smooth : ContDiffAt ℝ ⊤ b 0
  level : ∀ᶠ t in 𝓝 (0:ℝ), dir F n (levelPath y e n b t)=dir F n y

abbrev hess (F : Direction → ℝ) := fderiv ℝ (fderiv ℝ F)

theorem normal_level_exists {F : Direction → ℝ} {y n : Direction}
    (hf : ContDiffAt ℝ ⊤ F y) (hn : hess F y n n ≠ 0) (e : Direction) :
    ∃ b, NormalLevel F y e n b := by
  let P := fun w : Direction => y+w.1 • e+w.2 • n
  have p0 : P 0=y := by simp [P]
  have sm : ContDiffAt ℝ ⊤ P 0 := by unfold P; fun_prop
  have s : ContDiffAt ℝ ⊤ F (P 0) := p0.symm ▸ hf
  let g := fun w => dir F n (P w)
  have gs : ContDiffAt ℝ ⊤ g 0 := (dir_smooth s n).comp 0 sm
  have dy : fderiv ℝ g 0 ey=hess F y n n := by
    have d := ((hasDerivAt_id' (0:ℝ)).smul_const n).const_add y
    have a := ((dir_smooth hf n).differentiableAt (by simp)).hasFDerivAt
    have b : HasDerivAt (fun t : ℝ => y+t • n) n 0 := by simpa using d
    have i : HasDerivAt (fun t : ℝ => ((0,t):Direction)) ey 0 :=
      (hasDerivAt_const _ (0:ℝ)).prodMk (hasDerivAt_id' _)
    have j : HasDerivAt (fun t : ℝ => g (0,t)) (fderiv ℝ g 0 ey) 0 :=
      (gs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 i
    have k := (show HasFDerivAt (dir F n) (fderiv ℝ (dir F n) y) (y+(0:ℝ) • n) by
      simpa using a).comp_hasDerivAt 0 b
    have l : HasDerivAt (fun t : ℝ => g (0,t)) (dir (dir F n) n y) 0 := by
      simpa [Function.comp_def,g,P,dir] using k
    exact (j.unique l).trans (dir_second hf n n)
  let G := fun w : Direction => (w.1,g w)
  have smooth : ContDiffAt ℝ ⊤ G 0 := contDiffAt_fst.prodMk gs
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g 0)
  have inj : Function.Injective L := by
    intro x z eq
    have a : x.1=z.1 := (congrArg Prod.fst eq : (L x).1=(L z).1)
    have b : fderiv ℝ g 0 x=fderiv ℝ g 0 z := congrArg Prod.snd eq
    have k : x-z=(x.2-z.2) • ey := by simp [ey,Prod.ext_iff,a]
    have q : fderiv ℝ g 0 (x-z)=0 := by rw [map_sub,b,sub_self]
    rw [k,map_smul,dy,smul_eq_mul] at q
    exact Prod.ext a (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right hn))
  have sur := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have d : HasFDerivAt G E.toContinuousLinearMap 0 :=
    hasFDerivAt_fst.prodMk (gs.differentiableAt (by simp)).hasFDerivAt
  have nz : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let inv := smooth.localInverse d nz
  have right : ∀ᶠ w in 𝓝 (G 0), G (inv w)=w :=
    (smooth.hasStrictFDerivAt' d nz).eventually_right_inverse
  let i := fun t : ℝ => (t,g 0)
  have is : ContDiffAt ℝ ⊤ i 0 := contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun t => (inv (i t)).2,congrArg Prod.snd (smooth.localInverse_apply_image d nz),
    ((smooth.to_localInverse d nz).comp (f := i) 0 is).snd,?_⟩
  filter_upwards [is.continuousAt.tendsto.eventually right] with t h
  have a : (inv (i t)).1=t := congrArg Prod.fst h
  have b : g (inv (i t))=g 0 := congrArg Prod.snd h
  simpa only [g,P,a,Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero,levelPath] using b

end Dispersion

end
end SlabHeat3D
