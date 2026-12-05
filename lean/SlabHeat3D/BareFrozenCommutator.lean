import SlabHeat3D.BarePolarEquation
import SlabHeat3D.BareDiagonalReturn
import SlabHeat3D.ImpactReversal
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

local notation "Mat" => Matrix Bool Bool ℂ
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
local notation "P" => bareProjector

def bareOddMatrix (A : Sym) (x : PacketPoint) : Mat :=
  (2:ℂ)⁻¹ • (A x-A (reflectWave x))

theorem bare_odd_polar (A : Sym) :
    barePolarRead (bareOddMatrix A) true=oddSymbol (barePolarRead A true) := by
  funext x
  simp only [barePolarRead,bareOddMatrix,smul_apply,smul_eq_mul,sub_apply,oddSymbol,
    div_eq_mul_inv,sub_mul,mul_sub,sum_sub_distrib]
  simp only [Fintype.sum_bool]
  ring

private theorem reflected_frequency (ν : ℝ) (x : PacketPoint) :
    bareFrequency ν (reflectWave x)=bareFrequency ν x := by
  have e (w : WaveCircle) : fourier 1 (-w)=conj (fourier 1 w) := by
    rw [fourier_apply,smul_neg]
    exact fourier_neg'
  simp only [bareFrequency,reflectWave,e,Complex.conj_re]

theorem bare_odd_transpose (A : Sym) (s : ∀ x i j,A (reverseWave x) j i=A x i j)
    (x : PacketPoint) : (bareOddMatrix A (reverseWave x))ᵀ=bareOddMatrix A x := by
  have e : reflectWave (reverseWave x)=reverseWave (reflectWave x) := by
    simp [reflectWave,reverseWave]
  ext i j
  simp only [transpose_apply,bareOddMatrix,smul_apply,sub_apply,s,e]

theorem bare_solution_symmetry (ν : ℝ) (A : Sym)
    (s : ∀ x i j,A (reverseWave x) j i=A x i j) (x : PacketPoint) :
    let R := barePolarSolution ν (bareOddMatrix A)
    (R (reverseWave x))ᵀ=R x ∧ R (reflectWave x)= -R x := by
  have e : bareOddMatrix A (reflectWave x)= -bareOddMatrix A x := by
    have b : reflectWave (reflectWave x)=x := by simp [reflectWave]
    rw [bareOddMatrix,b,bareOddMatrix,←smul_neg,neg_sub]
  dsimp only
  constructor
  · simp only [barePolarSolution,reverse_frequency,transpose_smul,transpose_sub,transpose_mul,
      bare_projector_transpose,bare_odd_transpose A s,Bool.not_true,Bool.not_false,mul_assoc]
  · simp only [barePolarSolution,reflected_frequency,e,mul_neg,neg_mul]
    rw [←smul_neg]
    exact congrArg _ (by abel)

/-- R9 after (75), R12 §4. On the same polynomial Q as in
BareCutComparison, the odd symbol minus the two branches used in
bareFrameRemainder is exactly the frozen drift of a continuous,
transpose symmetric, mirror odd solution. -/
theorem bare_frozen_commutator (p : 0<ν) {κ : Type} [Fintype κ] (Q : κ → SlabMode)
    (s : ∀ x i j,slabSymbol Q (reverseWave x) j i=slabSymbol Q x i j) :
    let A := bareOddMatrix (slabSymbol Q)
    let R := barePolarSolution ν A
    Continuous R ∧ ∀ x,(R (reverseWave x))ᵀ=R x ∧ R (reflectWave x)= -R x ∧
      (barePolarDrift ν x)ᴴ*R x+R x*barePolarDrift ν x=
        A x-of (branchMatrix (oddSymbol (bareFramePolar Q)) x) := by
  intro A R
  have a : Continuous (slabSymbol Q) := continuous_matrix (slab_symbol_continuous Q)
  have c : Continuous A := continuous_const.smul
    (a.sub (a.comp (by unfold reflectWave; fun_prop : Continuous reflectWave)))
  constructor
  · have d : Continuous (fun x => (2*(Complex.I*bareFrequency ν x))⁻¹) :=
      (continuous_const.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (dispersion_cont ν)))).inv₀
          (fun x => norm_pos_iff.mp ((by linarith : 0<2*ν).trans_le (bare_polar_gap p x)))
    exact d.smul (((continuous_const.mul c).mul continuous_const).sub
      ((continuous_const.mul c).mul continuous_const))
  · intro x
    obtain ⟨h,k⟩ := bare_solution_symmetry ν _ s x
    refine ⟨h,k,?_⟩
    have b := bare_polar_equation p (bareOddMatrix (slabSymbol Q))
      (fun y i j => congrArg (fun T : Mat => T i j) (bare_odd_transpose _ s y)) x
    rw [bare_odd_polar] at b
    exact b

end
end SlabHeat3D
