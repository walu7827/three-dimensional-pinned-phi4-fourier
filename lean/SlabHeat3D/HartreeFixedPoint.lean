import SlabHeat3D.HartreeResolvent
import Mathlib.Topology.MetricSpace.Contracting

namespace SlabHeat3D
open Matrix Function
open scoped NNReal BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}

def hartreeStep (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (v : Site n M → ℝ≥0) (i : Site n M) : ℝ≥0 :=
  ⟨hartreeDiagonal ν g ε (fun j => (v j:ℝ)) i,
    (physical_hartree_column_bounds hν hg hε (fun j => (v j).coe_nonneg) i).1.le⟩

theorem physical_hartree_contraction (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4) :
    ContractingWith (⟨3*ε/ν^4,by positivity⟩ : ℝ≥0) (hartreeStep (n:=n) (M:=M) hν hg hε) := by
  constructor
  · change 3*ε/ν^4<1; exact (div_lt_one (by positivity)).mpr hs
  · apply LipschitzWith.of_dist_le_mul
    intro v w
    apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr
    intro i
    change |hartreeDiagonal ν g ε (fun j => (v j:ℝ)) i-hartreeDiagonal ν g ε (fun j => (w j:ℝ)) i|≤_
    apply physical_hartree_diagonal_lipschitz hν hg hε (fun j => (v j).coe_nonneg) (fun j => (w j).coe_nonneg) i dist_nonneg
    intro j
    rw [abs_sub_comm]; exact dist_le_pi_dist v w j

/-- Construct the diagonal of the Hartree inverse for the actual slab.
The contraction regime is independent of layer count and face area. -/
def hartreeProfile (n M : ℕ) [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4) : Field n M :=
  fun i => ((physical_hartree_contraction (n:=n) (M:=M) hν hg hε hs).fixedPoint (hartreeStep hν hg hε) i : ℝ≥0)

theorem physical_hartree_self_consistent (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4) :
    let v := hartreeProfile n M hν hg hε hs
    (∀ i,0<v i ∧ v i≤1/ν^2) ∧ (∀ i,v i=(hartreeMatrix ν g ε v)⁻¹ i i) ∧
      ∀ w : Field n M,(∀ i,0≤w i) → (∀ i,w i=(hartreeMatrix ν g ε w)⁻¹ i i) → w=v := by
  intro v
  let h := physical_hartree_contraction (n:=n) (M:=M) hν hg hε hs
  let V := h.fixedPoint (hartreeStep hν hg hε)
  have hv (i) : 0≤v i := (V i).coe_nonneg
  have he (i) : hartreeDiagonal ν g ε v i=v i :=
    congrArg (fun u : Site n M → ℝ≥0 => (u i:ℝ)) h.fixedPoint_isFixedPt
  refine ⟨?_,fun i => (he i).symm,?_⟩
  · intro i; have b := physical_hartree_column_bounds hν hg hε hv i
    rw [he] at b; exact ⟨b.1,b.2.1⟩
  · intro w hw hfix
    let W := fun i => (⟨w i,hw i⟩ : ℝ≥0)
    have hh : IsFixedPt (hartreeStep hν hg hε) W := funext (fun i => Subtype.ext (hfix i).symm)
    exact congrArg (fun u : Site n M → ℝ≥0 => fun i => (u i:ℝ)) (h.fixedPoint_unique hh)

def physicalHartree (n M : ℕ) [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4) :=
  hartreeMatrix ν g ε (hartreeProfile n M hν hg hε hs)

theorem physical_Hartree_posDef (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4) :
    (physicalHartree n M hν hg hε hs).PosDef :=
  physical_hartree_posDef hν hg hε (fun i => ((physical_hartree_self_consistent (n:=n) (M:=M) hν hg hε hs).1 i).1.le)

end
end SlabHeat3D
