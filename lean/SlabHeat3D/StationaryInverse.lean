import SlabHeat3D.StationaryMap
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

variable {m : ℝ} {z e d k : RealTriple}

theorem stationary_injective (hm : 0<m) (v : RealTriple) (h : HessianPlane m z e d)
    (k : RealTriple) :
    Function.Injective (fderiv ℝ (stationaryMap z e d k) ((m,v),0)) := by
  let b : AngularPoint := ((m,v),0)
  let F := stationaryMap z e d k
  let L := fderiv ℝ F b
  have s : HasFDerivAt F L b :=
    ((stationary_map_smooth (p := b) hm z e d k).differentiableAt (by simp)).hasFDerivAt
  have proj : (ContinuousLinearMap.fst ℝ Control RealTriple).comp L=
      ContinuousLinearMap.fst ℝ Control RealTriple := by
    have a := (hasFDerivAt_fst (𝕜 := ℝ)).comp b s
    exact a.unique (show HasFDerivAt (fun x : AngularPoint => x.1) _ b from hasFDerivAt_fst)
  apply (LinearMap.ker_eq_bot (f := L.toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨u,r⟩ hr
  change L (u,r)=0 at hr
  have zero : u=0 := by
    have a := DFunLike.congr_fun proj (u,r)
    rw [ContinuousLinearMap.comp_apply,hr,map_zero] at a
    exact a.symm
  subst u
  have line : HasDerivAt (fun t : ℝ => ((m,v),t • r)) (0,r) 0 :=
    (hasDerivAt_const 0 (m,v)).prodMk (by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const r)
  have a : HasFDerivAt F L ((m,v),(0:ℝ) • r) := by rw [zero_smul]; exact s
  have der : HasDerivAt (fun t : ℝ => F ((m,v),t • r)) (L (0,r)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := F) 0 a line
  have eq := der.unique (stationary_vertical hm v z e d k r)
  rw [hr] at eq
  have t : r.1=0 := congrArg (fun x : AngularPoint => x.2.1) eq.symm
  have x : second m z (planeFrame e d k r) e=0 := congrArg (fun x : AngularPoint => x.2.2.1) eq.symm
  have y : second m z (planeFrame e d k r) d=0 := congrArg (fun x : AngularPoint => x.2.2.2) eq.symm
  have w : planeFrame e d k r=r.2.1 • e+r.2.2 • d := by
    change r.1 • k+(r.2.1 • e+r.2.2 • d)=_
    rw [t,zero_smul,zero_add]
  rw [w] at x y
  obtain ⟨i,j⟩ := h.kernel x y
  exact Prod.ext rfl (Prod.ext t (Prod.ext i j))

theorem stationary_inverse (hm : 0<m) {v : RealTriple} (hv : Stationary m v z)
    (h : HessianPlane m z e d) (k : RealTriple) :
    let b : AngularPoint := ((m,v),0)
    ∃ inv : AngularPoint → AngularPoint, inv b=b ∧ ContDiffAt ℝ ⊤ inv b ∧
      ∀ᶠ p in 𝓝 b, stationaryMap z e d k (inv p)=p := by
  intro b
  let F := stationaryMap z e d k
  let L := fderiv ℝ F b
  have fixed : F b=b := by
    simp [F,b,stationaryMap,framedAngle,hv e,hv d,Prod.ext_iff]
  have sm := stationary_map_smooth (p := b) hm z e d k
  have inj : Function.Injective L := stationary_injective hm v h k
  have sur := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
  let A := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have der : HasFDerivAt F A.toContinuousLinearMap b :=
    (sm.differentiableAt (by simp)).hasFDerivAt
  have nz : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let inv := sm.localInverse der nz
  have eq : inv (F b)=b := sm.localInverse_apply_image der nz
  have s : ContDiffAt ℝ ⊤ inv (F b) := sm.to_localInverse der nz
  have r : ∀ᶠ p in 𝓝 (F b), F (inv p)=p :=
    (sm.hasStrictFDerivAt' der nz).eventually_right_inverse
  rw [fixed] at eq s r
  exact ⟨inv,eq,s,r⟩

end Dispersion

end
end SlabHeat3D
