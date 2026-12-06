import SlabHeat3D.Haar205Compare
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M]

theorem char_wrap205 (k : SlabGrid n M) (h : RelativeStep) :
    slabChar k (-wrapStep n M h)=stepWave h (gridPoint 0 k).2 :=
  slab_char_step k ⟨false,false,h.1,h.2.1,h.2.2,fun _ => 0,continuous_const⟩

variable {ι : Type} [Fintype ι] (R : ι → RowTerm)

private theorem line_rows205 (z : Site n M) :
    bareGridLine 0 (fun x => ∑ i,rowSymbol (R i) x) z=
      ∑ i,if wrapStep n M (R i).step=z then rowValue (R i) 0 else 0 := by
  have b : (slabVolume n M:ℂ)≠0 := Complex.ofReal_ne_zero.mpr slab_volume_pos.ne'
  unfold bareGridLine
  simp only [mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have a (k : SlabGrid n M) :
      slabChar k z*rowSymbol (R i) (gridPoint 0 k)=
        slabChar k (z+ -wrapStep n M (R i).step)*rowValue (R i) 0 := by
    rw [rowSymbol,slab_char_add,char_wrap205]
    change _*(_*_) = _*_*rowValue (R i) (gridPoint 0 k).1
    ring
  simp_rw [a]
  rw [←sum_mul,slab_char_sum,←sub_eq_add_neg]
  simp only [sub_eq_zero]
  by_cases q : wrapStep n M (R i).step=z
  · rw [if_pos q.symm,if_pos q]
    field_simp
  · simp [q,Ne.symm q]

/-- For a fixed finite expression the sampled cube agrees exactly once
distinct displacements stay distinct. Repeated terms at one displacement
are added before taking the cube. -/
theorem wrap_cube205 (k : SlabGrid n M)
    (inj : Set.InjOn (wrapStep n M) (Finset.univ.image (fun i => (R i).step) : Finset RelativeStep)) :
    finiteCube205 (fun x => ∑ i,rowSymbol (R i) x) k=
      haarCube205 (fun x => ∑ i,rowSymbol (R i) x) (gridPoint 0 k).2 := by
  classical
  let H := Finset.univ.image (fun i => (R i).step)
  have mem (i) : (R i).step ∈ H := mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  unfold finiteCube205 haarCube205
  rw [tsum_eq_sum (s:=H)]
  · symm
    apply sum_of_injOn (wrapStep n M) inj (fun _ _ => Finset.mem_univ _)
    · intro z _ hz
      have u (i) : wrapStep n M (R i).step≠z := fun e => hz ⟨_,mem i,e⟩
      simp [line_rows205,u]
    · intro h hh
      have u (i) : wrapStep n M (R i).step=wrapStep n M h ↔ (R i).step=h :=
        ⟨inj (mem i) hh,congrArg _⟩
      simp only [char_wrap205,line_rows205,local_finite_sum,u]
  · intro h hh
    have u (i) : (R i).step≠h := fun e => hh (e ▸ mem i)
    simp [local_finite_sum,u]

end
end SlabHeat3D.EulerSum
