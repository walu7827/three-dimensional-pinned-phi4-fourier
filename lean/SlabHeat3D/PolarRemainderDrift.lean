import SlabHeat3D.PolarBoardApprox
import SlabHeat3D.PolarRemainderBlocks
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

variable {ε : ℕ → ℝ} (p : 0<ν) (he : ∀ n,0≤ε n)

/-- R12 §4 applied to the projected R13 remainder. The solution is a
fixed finite translation with both exact board symmetries. -/
def polarTrial (T : ι → SlabMode) : Mat := of (packetOdd (slabQuantize T))

theorem polar_remainder_drift (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (small : Tendsto ε atTop (𝓝 0))
    (Q : ι → SlabMode) (h : PolarCharacters Q)
    (s : ∀ x i j,slabSymbol Q (reverseWave x) j i=slabSymbol Q x i j)
    {δ : ℝ} (d : 0<δ) :
    ∃ (κ : Type) (_ : Fintype κ) (T : κ → SlabMode) (K : ℝ),PolarCharacters T ∧ 0≤K ∧
      (∀ n,PairBound (polarTrial (n:=n) (M:=m n) T) K) ∧
      ∀ᶠ n in atTop,∀ q : 3*ε n<ν^4,
        let C := complexStiffness (energyDriftMatrix
          (hartreeEnergyRoot n (m n) p zero_le_one (he n) q))
        hsDistance (packetOdd (bareFrameRemainder (wrappedWindow g n) Q))
          (polarDriftAction C (polarTrial T))<δ := by
  obtain ⟨Y,a,b⟩ := polar_remainder_blocks p g hg hm Q h s
  have c := (bare_frozen_commutator p Q s).1
  obtain ⟨j,K,k,w,v⟩ := polar_board_approx p he g hg hm small c a (half_pos d)
  refine ⟨_,inferInstance,polarSolutionModes (barePolarSolution ν (bareOddMatrix (slabSymbol Q))) j,K,polar_solution_characters _ j,k,w,?_⟩
  filter_upwards [b.eventually (gt_mem_nhds (half_pos d)),v] with n u l
  intro q
  exact (hs_distance_triangle _ (packetOdd (Y n)) _).trans_lt
    ((add_lt_add u (l q)).trans_eq (add_halves δ))

end
end SlabHeat3D
