import SlabHeat3D.Opposite44Resolution
import SlabHeat3D.Opposite44Read
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Ω" => PacketIndex n M × WaveCircle

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    (L : ι → SlabMode) (R : κ → SlabMode) (F : τ → SlabMode)

def board44 (P : ι → SlabMode) : Mat := slabQuantize P

def conjugateMode44 (t : SlabMode) : SlabMode :=
  {t with coeff := fun x => conj (t.coeff x)
          continuous := Complex.continuous_conj.comp t.continuous}

theorem opposite44_conjugate (U : Root) (t : ℝ) (i j : J) :
    conj ((board44 (n:=n) (M:=M) (conjugateMode44 ∘ R)*evolutionMatrix U t) i j)=
      (board44 (n:=n) (M:=M) R*evolutionMatrix U t) i j := by
  simp [Matrix.mul_apply,board44,slabQuantize,modeMatrix,conjugateMode44,modeStep,
    evolutionMatrix,apply_ite]

theorem opposite44_evolution (U : Root) (t : ℝ) (v : J → ℂ) :
    evolutionMatrix U t *ᵥ v=slabEvolution U t v := by
  funext i
  unfold slabEvolution Matrix.mulVec dotProduct evolutionMatrix
  exact sum_congr rfl (fun j _ => mul_comm _ _)

theorem opposite44_packet (U : Root) (t : ℝ) (u : Fin (n+1) → ℂ) (q : Ω) :
    overlap44 (fun i => packetRow u ((board44 (n:=n) (M:=M) L*evolutionMatrix U t*board44 (n:=n) (M:=M) F) i) q)
      (fun i => packetRow u ((board44 (n:=n) (M:=M) R*evolutionMatrix U t) i) q)=
      overlapRead44 L R F U t u q := by
  change overlap44 ((board44 (n:=n) (M:=M) L*evolutionMatrix U t*board44 (n:=n) (M:=M) F) *ᵥ slabPacket u q)
    ((board44 (n:=n) (M:=M) R*evolutionMatrix U t) *ᵥ slabPacket u q)=_
  simp only [←Matrix.mulVec_mulVec,opposite44_evolution]
  rfl

/-- Bilinear diagonal of (93) in the energy coordinates. -/
def absDiag44 (A : Mat) := (∑ i,‖A i i‖)/slabVolume n M

theorem opposite44_bilinear (U : Root) (t : ℝ) :
    absDiag44 (board44 (n:=n) (M:=M) L*evolutionMatrix U t*board44 (n:=n) (M:=M) F*(board44 (n:=n) (M:=M) R*evolutionMatrix U t)ᵀ)=
      diagonalMean44 (board44 (n:=n) (M:=M) L*evolutionMatrix U t*board44 (n:=n) (M:=M) F)
        (board44 (n:=n) (M:=M) (conjugateMode44 ∘ R)*evolutionMatrix U t) := by
  unfold absDiag44 diagonalMean44
  simp_rw [opposite44_conjugate]
  rfl

end
end SlabHeat3D.EulerSum
