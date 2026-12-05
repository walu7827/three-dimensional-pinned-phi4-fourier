import SlabHeat3D.PolarBlockLimit
import SlabHeat3D.PolarSymbolLimit
import SlabHeat3D.SourceMirror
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

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

theorem polar_action_gap (A B R : Mat) {K : ℝ} (k : 0≤K) (h : PairBound R K) :
    hsDistance (polarDriftAction A R) (polarDriftAction B R)≤
      2*K*hsDistance A B := by
  have r := hs_distance_right R Aᵀ Bᵀ k
    (matrix_pair_action (A:=Rᵀ) k (pair_transpose h))
  rw [hs_distance_transpose] at r
  exact (polar_distance_add _ _ _ _).trans
    ((add_le_add r (hs_distance_left R A B k (matrix_pair_action k h))).trans_eq (by ring))

open private drift_reflection from SlabHeat3D.SourceMirror

theorem polar_action_project (C R : Mat)
    (c : C.submatrix packetMirror packetMirror=C) :
    polarDriftAction C (of (packetOdd R))=of (packetOdd (polarDriftAction C R)) := by
  let m := fun A : Mat => A.submatrix packetMirror packetMirror
  let u := fun A : Mat => A+Aᵀ
  have e (A : Mat) : of (packetOdd A)=(4:ℂ)⁻¹ • (u A-m (u A)) := by
    ext i j
    simp only [of_apply,packetOdd,packetSym,smul_apply,smul_eq_mul,u,m,add_apply,
      sub_apply,transpose_apply,submatrix_apply]
    ring
  have f : m (u (polarDriftAction C R))=Cᵀ*m (u R)+m (u R)*C := by
    have t : (Cᵀ).submatrix packetMirror packetMirror=Cᵀ :=
      congrArg Matrix.transpose c
    have plus (A B : Mat) : (A+B).submatrix packetMirror packetMirror=
        A.submatrix packetMirror packetMirror+B.submatrix packetMirror packetMirror := rfl
    simp only [m,u,polarDriftAction,transpose_add,transpose_mul,transpose_transpose,
      plus,←submatrix_mul_equiv _ _ packetMirror packetMirror packetMirror,c,t,add_mul,mul_add]
    abel_nf
  rw [e,e,f]
  unfold polarDriftAction u
  rw [mul_smul_comm,smul_mul_assoc,←smul_add]
  simp only [transpose_add,transpose_mul,transpose_transpose,mul_sub,sub_mul,mul_add,add_mul]
  abel_nf

theorem polar_actual_project (p : 0<ν) {ε : ℝ} (he : 0≤ε) (s : 3*ε<ν^4) (R : Mat) :
    let C := complexStiffness (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one he s))
    polarDriftAction C (of (packetOdd R))=of (packetOdd (polarDriftAction C R)) := by
  apply polar_action_project
  ext i j
  exact congrArg Complex.ofReal (drift_reflection p he s i j)

theorem polar_action_blocks (D : SpatialPolynomial) (R : Sym) (j : ℕ) :
    HasBlocks (m:=m)
      (fun _ => polarDriftAction D.matrix (of (slabQuantize (polarSolutionModes R j))))
      (polarSymbolAction (fun x => slabSymbol D.terms x) (fun x => slabSymbol (polarSolutionModes R j) x)) := by
  have d := spatial_blocks (m:=m) D
  have r := polynomial_blocks (m:=m) _ (polar_solution_characters R j)
  exact polar_blocks_add (blocks_mul (blocks_transpose d) r) (blocks_mul r d)

end
end SlabHeat3D
