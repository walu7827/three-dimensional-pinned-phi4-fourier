import SlabHeat3D.SlabAxes
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

def axisPull (i : Option Bool) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (axisPoint i) (axis_point_law i)

theorem axis_pull_ae (i : Option Bool) (f : H) :
    ⇑(axisPull i f) =ᵐ[μ] ⇑f ∘ axisPoint i :=
  Lp.coeFn_compMeasurePreserving _ (axis_point_law i)

theorem axis_pull_twice (i : Option Bool) (f : H) : axisPull i (axisPull i f)=f := by
  apply Lp.ext
  filter_upwards [axis_pull_ae i (axisPull i f),
    (axis_point_law i).quasiMeasurePreserving.ae (axis_pull_ae i f)] with x e u
  exact e.trans (u.trans (congrArg f (axis_twice i x)))

theorem axis_pull_comm (i j : Option Bool) (f : H) :
    axisPull i (axisPull j f)=axisPull j (axisPull i f) := by
  apply Lp.ext
  filter_upwards [axis_pull_ae i (axisPull j f),axis_pull_ae j (axisPull i f),
    (axis_point_law i).quasiMeasurePreserving.ae (axis_pull_ae j f),
    (axis_point_law j).quasiMeasurePreserving.ae (axis_pull_ae i f)] with x a b c d
  exact (a.trans c).trans ((congrArg f (axis_comm j i x)).trans (b.trans d).symm)

end
end SlabHeat3D
