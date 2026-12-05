import SlabHeat3D.PolarBlockLimit
import SlabHeat3D.PolarSymbolLimit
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

/-- Use the same finite shifts as in the short return. The mirror
changes the row by one grid step, accounted for by polar_mirror_near. -/
theorem polar_remainder_blocks (p : 0<ν) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (Q : ι → SlabMode) (h : PolarCharacters Q)
    (s : ∀ x i j,slabSymbol Q (reverseWave x) j i=slabSymbol Q x i j) :
    let R := barePolarSolution ν (bareOddMatrix (slabSymbol Q))
    ∃ Y : ∀ n,Matrix (E n) (E n) ℂ,
      HasBlocks (m:=m) Y (polarSymbolAction (barePolarDrift ν) R) ∧
      Tendsto (fun n => hsDistance
        (packetOdd (bareFrameRemainder (M:=m n) (wrappedWindow g n) Q))
        (packetOdd (Y n))) atTop (𝓝 0) := by
  intro R
  obtain ⟨T,t⟩ := polar_read_modes Q h
  let Z := branchPolynomial (oddPolynomial T)
  let U := fun n => of (slabQuantize (n:=n) (M:=m n) Q)
  let W := fun n => of (slabQuantize (n:=n) (M:=m n) (oddMirrorMode ∘ Q))
  let Y := fun n => (2:ℂ)⁻¹ • (U n+W n)-of (slabQuantize (n:=n) (M:=m n) Z)
  have e : polarSymbolAction (barePolarDrift ν) R=
      fun x => (2:ℂ)⁻¹ • (of (slabSymbol Q x)+of (slabSymbol (oddMirrorMode ∘ Q) x))-
        of (slabSymbol Z x) := by
    funext x
    rw [polarSymbolAction,polar_drift_reverse]
    have q := ((bare_frozen_commutator p Q s).2 x).2.2
    change _=bareOddMatrix (slabSymbol Q) x-
      of (branchMatrix (oddSymbol (barePolarRead (slabSymbol Q) true)) x) at q
    rw [show R=barePolarSolution ν (bareOddMatrix (slabSymbol Q)) from rfl,q]
    unfold Z
    rw [branch_polynomial_symbol,odd_polynomial_value,t]
    have v : of (slabSymbol (oddMirrorMode ∘ Q) x)= -of (slabSymbol Q (reflectWave x)) := by
      ext i j
      simp [slabSymbol,odd_mirror_mode_symbol]
    rw [v,←sub_eq_add_neg]
    rfl
  refine ⟨Y,?_,?_⟩
  · rw [e]
    exact polar_blocks_sub (polar_blocks_scale (polar_blocks_add
      (polynomial_blocks (m:=m) Q h)
      (polynomial_blocks (m:=m) _ (polar_mirror_characters Q h))) _)
      (polynomial_blocks (m:=m) Z (polar_branch_characters _))
  let P := fun n => of (packetHessian (M:=m n) (wrappedWindow g n) (oddSymbol (bareFramePolar Q)))
  have b : HSNear (m:=m) (fun n => P n) (fun _ => slabQuantize Z) := by
    have u := odd_polynomial_limit g hg hm T
    rw [t] at u
    exact u
  have a := (HSNear.refl (m:=m) (fun n => U n)).mid (polar_mirror_near g hg hm Q h)
  have v := polar_near_distance (polar_near_sub a b)
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) v
  let H := of (fun i j => (U n i j+ -U n (packetMirror i) (packetMirror j))/2)
  have eq : packetOdd (bareFrameRemainder (M:=m n) (wrappedWindow g n) Q)=
      packetOdd (H-P n) := (polar_project_same (U n) (P n)).symm
  rw [eq]
  refine (polar_distance_project (H-P n) (Y n)).trans_eq ?_
  have z : (2:ℂ)⁻¹ • (U n+W n)=of (fun i j => (U n i j+W n i j)/2) := by
    ext i j
    simp [div_eq_mul_inv,mul_comm]
  unfold Y
  rw [z]
  rfl

end
end SlabHeat3D
