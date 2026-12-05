import SlabHeat3D.BareProjector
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

/-- R9 after (75). In the energy basis the two eigenvalues are
−iΩ and +iΩ. -/
def barePolarDrift (ν : ℝ) (x : PacketPoint) : Mat :=
  (-(Complex.I*bareFrequency ν x)) • (P true-P false)

/-- The two off-diagonal blocks have opposite divisors. -/
def barePolarSolution (ν : ℝ) (A : Sym) (x : PacketPoint) : Mat :=
  (2*(Complex.I*bareFrequency ν x))⁻¹ •
    (P true*A x*P false-P false*A x*P true)

theorem bare_polar_gap (p : 0<ν) (x : PacketPoint) :
    2*ν≤‖2*(Complex.I*bareFrequency ν x)‖ := by
  have b (y : WaveCircle) : (fourier 1 y).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have v := bare_frequency_pos p x
  have q : ν≤bareFrequency ν x := by
    apply le_of_sq_le_sq _ v.le
    rw [bare_frequency_square p,limitingNormalMass]
    linarith only [b x.2.1,b x.2.2.1,b x.2.2.2]
  simpa [norm_mul,abs_of_pos v] using mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ)≤2)

private theorem blocks (A : Mat) :
    let K := P true-P false
    let Y := P true*A*P false-P false*A*P true
    let Z := P true*A*P false+P false*A*P true
    K*Y=Z ∧ Y*K= -Z := by
  dsimp only
  constructor
  · simp [sub_mul,mul_sub,←mul_assoc,bare_projector_mul]
  · simp [sub_mul,mul_sub,mul_assoc,bare_projector_mul]
    abel

theorem bare_polar_equation (p : 0<ν) (A : Sym)
    (e : ∀ x i j,A (reverseWave x) j i=A x i j) (x : PacketPoint) :
    (barePolarDrift ν x)ᴴ*barePolarSolution ν A x+barePolarSolution ν A x*barePolarDrift ν x=
      A x-of (branchMatrix (barePolarRead A true) x) := by
  have v : 2*(Complex.I*bareFrequency ν x)≠0 :=
    norm_pos_iff.mp ((by linarith : 0<2*ν).trans_le (bare_polar_gap p x))
  have a : (barePolarDrift ν x)ᴴ=(Complex.I*bareFrequency ν x) • (P true-P false) := by
    simp [barePolarDrift,bare_projector_star]
  obtain ⟨h,k⟩ := blocks (A x)
  rw [bare_projector_split A e,a,barePolarSolution,barePolarDrift,
    smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,h,k,
    smul_neg,smul_neg,smul_smul,smul_smul,←sub_eq_add_neg,←sub_smul]
  have q : (Complex.I*bareFrequency ν x)*(2*(Complex.I*bareFrequency ν x))⁻¹-
      (2*(Complex.I*bareFrequency ν x))⁻¹*(-(Complex.I*bareFrequency ν x))=1 := by
    exact (show _=2*(Complex.I*bareFrequency ν x)*(2*(Complex.I*bareFrequency ν x))⁻¹ by
      ring).trans (mul_inv_cancel₀ v)
  rw [q,one_smul]

end
end SlabHeat3D
