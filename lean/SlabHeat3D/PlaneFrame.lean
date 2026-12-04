import SlabHeat3D.HessianPlane
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

def planeSpan (e d : RealTriple) : Direction →ₗ[ℝ] RealTriple where
  toFun r := r.1 • e+r.2 • d
  map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' := by intro a x; simp [smul_add,smul_smul]

def planeFrame (e d k : RealTriple) : RealTriple →ₗ[ℝ] RealTriple where
  toFun r := r.1 • k+planeSpan e d r.2
  map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]; abel
  map_smul' := by intro a x; simp [smul_add,smul_smul]

def frameCL (e d k : RealTriple) := (planeFrame e d k).toContinuousLinearMap

structure RegularFrame (m : ℝ) (z e d k : RealTriple) : Prop extends HessianPlane m z e d where
  bij : Function.Bijective (planeFrame e d k)

variable {m : ℝ} {z e d k : RealTriple}

theorem HessianPlane.extend (h : HessianPlane m z e d) : ∃ k, RegularFrame m z e d k := by
  have outside : ∃ k, k ∉ LinearMap.range (planeSpan e d) := by
    by_contra! all
    have eq : LinearMap.range (planeSpan e d)=⊤ := top_unique (fun x _ => all x)
    have a := (planeSpan e d).finrank_range_le
    rw [eq] at a
    simp [RealTriple,Direction,Module.finrank_prod] at a
  obtain ⟨k,hk⟩ := outside
  have inj : Function.Injective (planeFrame e d k) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro r hr
    change r.1 • k+planeSpan e d r.2=0 at hr
    have t : r.1=0 := by
      by_contra nz
      apply hk
      refine ⟨(-r.1⁻¹) • r.2,?_⟩
      have eq : planeSpan e d r.2= -(r.1 • k) := by rw [eq_neg_iff_add_eq_zero]; rwa [add_comm]
      rw [map_smul,eq,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ nz]
    rw [t,zero_smul,zero_add] at hr
    change r.2.1 • e+r.2.2 • d=0 at hr
    have zero (u) : second m z (r.2.1 • e+r.2.2 • d) u=0 := by
      rw [hr]
      simp [second,bend,slope,dot3]
    obtain ⟨i,j⟩ := h.kernel (zero e) (zero d)
    exact Prod.ext t (Prod.ext i j)
  exact ⟨k,h,inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem regular_frame (rank : ¬SmallRank m z) : ∃ e d k, RegularFrame m z e d k := by
  obtain ⟨e,d,h⟩ := hessian_plane rank
  exact ⟨e,d,h.extend⟩

theorem first_frame (m : ℝ) (v z e d k r : RealTriple) :
    first m v z (planeFrame e d k r)=r.1*first m v z k+
      r.2.1*first m v z e+r.2.2*first m v z d := by
  change first m v z (r.1 • k+(r.2.1 • e+r.2.2 • d))=_
  simp only [first,slope,dot3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end Dispersion

end
end SlabHeat3D
