import SlabHeat3D.TorusHartreeResolvent
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators NNReal
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

private def moveSite (t : I) : I ≃ I where
  toFun i := i+t
  invFun i := i-t
  left_inv i := by simp
  right_inv i := by simp

private theorem torus_constant_shift (ν g ε c : ℝ) (t : I) :
    let P := torusHartree ν g ε (fun _ : I => c)
    P.submatrix (moveSite t) (moveSite t)=P := by
  intro P
  let e := moveSite t
  have shift (h : I) (q : Field n M) (i : I) :
      cycleDifference h (q ∘ e) i=cycleDifference h q (e i) := by
    dsimp [cycleDifference,e,moveSite]
    rw [show i+h+t=i+t+h by abel,show i-h+t=i+t-h by abel]
  have cov (q : Field n M) (i : I) : (P *ᵥ (q ∘ e)) i=(P *ᵥ q) (e i) := by
    dsimp only [P]; rw [torus_hartree_stencil,torus_hartree_stencil]; simp only [shift,Function.comp_apply]
  ext i j
  have s := cov (Pi.single (e j) 1) i
  have eq : (Pi.single (e j) (1:ℝ) : Field n M) ∘ e=Pi.single j 1 := by
    funext l; simp [Pi.single_apply]
  rw [eq,mulVec_single_one,mulVec_single_one] at s
  exact s.symm

theorem torus_constant_green_diagonal (ν g ε c : ℝ) (i : I) :
    (torusHartree ν g ε (fun _ : I => c))⁻¹ i i=(torusHartree ν g ε (fun _ : I => c))⁻¹ 0 0 := by
  let P := torusHartree ν g ε (fun _ : I => c)
  have e := congrArg (fun A : Matrix I I ℝ => A⁻¹) (torus_constant_shift ν g ε c i)
  change (P.submatrix (moveSite i) (moveSite i))⁻¹=P⁻¹ at e
  rw [inv_submatrix_equiv] at e
  simpa [Matrix.submatrix_apply,moveSite] using congrArg (fun A : Matrix I I ℝ => A 0 0) e

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
def periodicHartreeStep (n M : ℕ) [NeZero M] (c : ℝ≥0) : ℝ≥0 :=
  ⟨(torusHartree ν g ε (fun _ : Site n M => (c:ℝ)))⁻¹ 0 0,
    torus_green_nonnegative hν hg hε (fun _ => c.coe_nonneg) 0 0⟩

theorem periodic_hartree_contraction (n M : ℕ) [NeZero M] (hs : 3*ε<ν^4) :
    ContractingWith (⟨3*ε/ν^4,by positivity⟩ : ℝ≥0) (periodicHartreeStep hν hg hε n M) := by
  constructor
  · change 3*ε/ν^4<1; exact (div_lt_one (by positivity)).mpr hs
  · apply LipschitzWith.of_dist_le_mul; intro c d
    exact torus_diagonal_lipschitz (n:=n) (M:=M) hν hg hε c.coe_nonneg d.coe_nonneg 0

def periodicHartreeValue (n M : ℕ) [NeZero M] (hs : 3*ε<ν^4) : ℝ :=
  ((periodic_hartree_contraction hν hg hε n M hs).fixedPoint (periodicHartreeStep hν hg hε n M) : ℝ≥0)

/-- Same-size full-torus comparison. The scalar solves the inverse
diagonal equation at every site, and is unique among nonnegative constants. -/
theorem physical_periodic_hartree_value (n M : ℕ) [NeZero M] (hs : 3*ε<ν^4) :
    let c := periodicHartreeValue hν hg hε n M hs
    0<c ∧ c≤1/ν^2 ∧ (∀ i : Site n M,c=(torusHartree ν g ε (fun _ => c))⁻¹ i i) ∧
      ∀ d : ℝ,0≤d → d=(torusHartree ν g ε (fun _ : Site n M => d))⁻¹ 0 0 → d=c := by
  intro c
  let h := periodic_hartree_contraction hν hg hε n M hs
  let C := h.fixedPoint (periodicHartreeStep hν hg hε n M)
  have c0 : 0≤c := C.coe_nonneg
  have e : (torusHartree ν g ε (fun _ : Site n M => c))⁻¹ 0 0=c := congrArg (fun z : ℝ≥0 => (z:ℝ)) h.fixedPoint_isFixedPt
  let P := torusHartree ν g ε (fun _ : Site n M => c)
  have hp : P.PosDef := torus_hartree_posDef hν hg hε (fun _ => c0)
  refine ⟨e ▸ hp.inv.diag_pos (i:=0),?_,?_,?_⟩
  · rw [←e]; exact torus_green_entry_le hν hg hε (fun _ => c0) 0 0
  · intro i; rw [torus_constant_green_diagonal]; exact e.symm
  · intro d hd he; let D : ℝ≥0 := ⟨d,hd⟩
    have hf : Function.IsFixedPt (periodicHartreeStep hν hg hε n M) D := Subtype.ext he.symm
    exact congrArg (fun t : ℝ≥0 => (t:ℝ)) (h.fixedPoint_unique hf)

end
end SlabHeat3D
