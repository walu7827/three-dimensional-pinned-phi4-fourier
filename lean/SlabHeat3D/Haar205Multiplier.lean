import SlabHeat3D.Haar205Sample
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ

/-- Inverse grid transform of a symbol preserving real fields. The reversed
argument compensates for the sign in bare_line_transform. -/
def sampled205 (F : Sym) : G := Matrix.of fun a b =>
  (bareGridLine 0 (fun z => F (-z.2) (packetMomentum a) (packetMomentum b))
    (-packetSite b+packetSite a)).re

theorem sampled_action205 (F : Sym) (r : ∀ k i j,conj (F (-k) i j)=F k i j)
    (v : J → ℂ) (k : SlabGrid n M) (i : Bool) :
    gridPair (complexStiffness (sampled205 F) *ᵥ v) k i=
      ∑ j,F (gridPoint 0 k).2 i j*gridPair v k j := by
  have a (j : Bool) (z : I) :
      let y := bareGridLine 0 (fun x => F (-x.2) i j) z
      (y.re:ℂ)=y := by
    apply Complex.conj_eq_iff_re.mp
    simp only [bareGridLine,map_div₀,map_sum,map_mul,Complex.conj_ofReal,slab_char_conj,r]
    congr 1
    symm
    rw [←Equiv.sum_comp (Equiv.neg (SlabGrid n M))]
    refine sum_congr rfl fun l _ => ?_
    change slabChar (-l) z*F (-(gridPoint 0 (-l)).2) i j=_
    rw [bare_char_reverse,bare_grid_reverse]
    simp [reverseWave]
  let A : Matrix J J ℂ := complexStiffness (sampled205 F)
  have e (j : Bool) (y : I) :
      gridTransform (fun x => A (energyIndex i x) (energyIndex j y)) k=
        slabChar k y*F (gridPoint 0 k).2 i j := by
    have b (x : I) : A (energyIndex i x) (energyIndex j y)=
        bareGridLine 0 (fun z => F (-z.2) i j) (-y+x) := by
      simp only [A,complexStiffness,Matrix.map_apply,sampled205,of_apply,
        (energy_index_read _ _).1,(energy_index_read _ _).2]
      exact a j _
    simp_rw [b,bare_line_transform,bare_grid_reverse]
    simp [reverseWave]
  change gridPair (A *ᵥ v) k i=_
  simp only [gridPair,gridTransform,mulVec,dotProduct,mul_sum]
  rw [sum_comm,energy_index_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [←mul_assoc,←sum_mul]
  change (∑ y,gridTransform (fun x => A (energyIndex i x) (energyIndex j y)) k*
    v (energyIndex j y))=_
  simp_rw [e]
  exact sum_congr rfl fun y _ => by ring

end
end SlabHeat3D.EulerSum
