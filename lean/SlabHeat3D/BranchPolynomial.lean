import SlabHeat3D.BranchMatrixLimit
import SlabHeat3D.FaceHSApproximation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

/-- A scalar trigonometric monomial in periodic X and the three angles. -/
structure ScalarMode where
  weight : ℂ
  position : ℤ
  normal : ℤ
  first : ℤ
  second : ℤ

def scalarModeValue (t : ScalarMode) (x : PacketPoint) :=
  t.weight*fourier t.position (unitAngle x.1)*
    (fourier t.normal x.2.1*(fourier t.first x.2.2.1*fourier t.second x.2.2.2))

def polarMode (t : ScalarMode) (s i j : Bool) : SlabMode where
  output := i
  input := j
  normal := if s then t.normal else -t.normal
  first := if s then t.first else -t.first
  second := if s then t.second else -t.second
  coeff := fun x => t.weight*fourier t.position (unitAngle x)*energyPolar s i*conj (energyPolar s j)
  continuous := by fun_prop

theorem polar_mode_value (t : ScalarMode) (s i j : Bool) (x : PacketPoint) :
    modeValue (polarMode t s i j) x=
      branchAmplitude (scalarModeValue t) x s*energyPolar s i*conj (energyPolar s j) := by
  have e (h : ℤ) (k : WaveCircle) : fourier (-h) k=fourier h (-k) := by
    rw [fourier_apply,fourier_apply,neg_smul,smul_neg]
  cases s <;> simp only [modeValue,modePhase,polarMode,branchAmplitude,scalarModeValue,
    if_true,Bool.false_eq_true,if_false,e] <;> ring

variable {ι : Type*} [Fintype ι]

def scalarPolynomial (T : ι → ScalarMode) (x : PacketPoint) := ∑ l,scalarModeValue (T l) x

theorem scalar_polynomial_cont (T : ι → ScalarMode) : Continuous (scalarPolynomial T) := by
  unfold scalarPolynomial scalarModeValue
  fun_prop

/-- Construct the matrix polynomial for the given scalar test, including
both projectors. Reversing the branch reverses all three lattice shifts. -/
def branchPolynomial (T : ι → ScalarMode) (l : Bool × ι × Bool × Bool) :=
  polarMode (T l.2.1) l.1 l.2.2.1 l.2.2.2

theorem branch_polynomial_symbol (T : ι → ScalarMode) (x : PacketPoint) :
    slabSymbol (branchPolynomial T) x=branchMatrix (scalarPolynomial T) x := by
  funext i j
  simp only [slabSymbol,branchPolynomial,Fintype.sum_prod_type,modeSymbol,polar_mode_value,
    branchMatrix,polarSymbol]
  apply sum_congr rfl
  intro s _
  have h : branchAmplitude (scalarPolynomial T) x s=
      ∑ l,branchAmplitude (scalarModeValue (T l)) x s := by
    cases s <;> simp [branchAmplitude,scalarPolynomial]
  rw [h,sum_mul,sum_mul]
  apply sum_congr rfl
  intro l _
  simp [polarMode]

/-- R12 §5 up to the first symmetry projection. The polynomial used
for comparison is constructed from the scalar input itself. -/
theorem unprojected_polynomial_limit (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop) (T : ι → ScalarMode) :
    Tendsto (fun n => normalizedHSSq (slabQuantize (n:=n) (M:=m n) (branchPolynomial T)))
      atTop (𝓝 (2*symbolEnergy (scalarPolynomial T))) ∧
    Tendsto (fun n => normalizedHSPair (slabQuantize (M:=m n) (branchPolynomial T))
      (packetMatrix (wrappedWindow g n) (packetSample (scalarPolynomial T))))
      atTop (𝓝 ((2*symbolEnergy (scalarPolynomial T):ℝ):ℂ)) ∧
    Tendsto (fun n => normalizedHSSq (fun i j =>
      packetMatrix (wrappedWindow g n) (packetSample (M:=m n) (scalarPolynomial T)) i j-
        slabQuantize (branchPolynomial T) i j)) atTop (𝓝 0) := by
  have h := scalar_polynomial_cont T
  have e : ∀ x,x.1 ∈ Icc (0:ℝ) 1 →
      slabSymbol (branchPolynomial T) x=branchMatrix (scalarPolynomial T) x :=
    fun x _ => branch_polynomial_symbol T x
  exact ⟨(branch_hs_limit g hg hm h e).2,branch_pair_limit g hg hm h e,
    branch_matrix_limit g hg hm h e⟩

end
end SlabHeat3D
