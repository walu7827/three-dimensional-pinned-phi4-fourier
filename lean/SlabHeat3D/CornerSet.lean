import SlabHeat3D.AngleCube
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def cornerSet (a d : ℝ) : Set AngularPoint :=
  {p | p.1.1 ∈ Icc a d ∧ p.2 ∈ angleCube ∧ Stationary p.1.1 p.1.2 p.2 ∧ SmallRank p.1.1 p.2}

def liftStationary (r : ℝ × RealTriple) : AngularPoint :=
  ((r.1,Real.sin r.2.1/wave r.1 r.2,Real.sin r.2.2.1/wave r.1 r.2,
    Real.sin r.2.2.2/wave r.1 r.2),r.2)

theorem corner_compact {a d : ℝ} (ha : 0<a) : IsCompact (cornerSet a d) := by
  let S := Icc a d ×ˢ (angleCube ∩ {z | Corner z})
  have closed : IsClosed {z | Corner z} := by
    unfold Corner
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))
  have cp : IsCompact S := isCompact_Icc.prod (angle_cube_compact.inter_right closed)
  have c : ContinuousOn liftStationary S := by
    intro r hr
    have nz := (wave_pos (ha.trans_le hr.1.1) r.2).ne'
    have w : Continuous (fun q : ℝ × RealTriple => wave q.1 q.2) := by
      unfold wave latticeEnergy
      fun_prop
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_fst.prodMk
      (((Real.continuous_sin.comp (continuous_snd.fst)).continuousAt.div w.continuousAt nz).prodMk
        (((Real.continuous_sin.comp (continuous_snd.snd.fst)).continuousAt.div w.continuousAt nz).prodMk
          ((Real.continuous_sin.comp (continuous_snd.snd.snd)).continuousAt.div w.continuousAt nz)))).prodMk
      continuousAt_snd
  have eq : cornerSet a d=liftStationary '' S := by
    ext p
    constructor
    · rintro ⟨m,z,v,h⟩
      refine ⟨(p.1.1,p.2),⟨m,z,(small_rank_iff (ha.trans_le m.1) _).mp h⟩,?_⟩
      exact Prod.ext (Prod.ext rfl ((stationary_iff _ _ _).mp v).symm) rfl
    · rintro ⟨r,⟨m,z,h⟩,rfl⟩
      exact ⟨m,z,(stationary_iff _ _ _).mpr rfl,(small_rank_iff (ha.trans_le m.1) _).mpr h⟩
  rw [eq]
  exact cp.image_of_continuousOn c

end Dispersion

end
end SlabHeat3D
