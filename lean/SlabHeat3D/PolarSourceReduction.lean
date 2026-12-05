import SlabHeat3D.PolarRemainderDrift
import SlabHeat3D.PolarOutputMirror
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

local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {B η : ℝ}

/-- The remaining test is built from one fixed polynomial before
the board limit. Its coefficient bound may depend on that polynomial. -/
def PolarSourceReduction (B L η : ℝ) (F : ∀ n,Matrix (S n) (S n) ℝ → Matrix (E n) (E n) ℂ)
    (z : H) (g : 𝓢(ℝ,ℂ)) (δ : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (T : κ → SlabMode) (K : ℝ),PolarCharacters T ∧ 0≤K ∧
    (∀ n,PairBound (polarTrial (n:=n) (M:=m n) T) K) ∧
    ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let U := hartreeEnergyRoot n (m n) p zero_le_one (he n) s
      let C := complexStiffness (energyDriftMatrix U)
      let r := sourceRead (n:=n) (M:=m n) ν 1 (ε n) (B*n) (η/n)
      ‖r (cutReturn U (F n U) (min L (B*n)) 0 (η/n))+
        r (fourthWick U (packetHessianL2 (wrappedWindow g n) (bareFrameClass z)))-
        r (fourthWick U (polarDriftAction C (polarTrial T)))‖<δ

private theorem source_step {e : ℝ} (v : 0≤e) (s : 3*e<ν^4)
    (hn : 0<n) (hb : 0≤B) (ξ : ℝ) (A : Mat)
    (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (u : Fin (n+1) → ℂ) (Q : ι → SlabMode) (D : Mat) (w : ℂ) {a δ : ℝ}
    (b : shortSourceCost ν B*(2*a+a)≤δ/2) :
    let U := hartreeEnergyRoot n M p zero_le_one v s
    let r := sourceRead (n:=n) (M:=M) ν 1 e (B*n) ξ
    let Y := bareFrameRemainder (M:=M) u Q
    hsDistance (integratedHessian (Ioc 0 L) (fourthOutput U A) ξ) (slabQuantize Q)<a →
    hsDistance (packetOdd Y) D<a → ‖w-r (fourthWick U Y)‖<δ/2 →
    ‖w-r (fourthWick U D)‖<δ := by
  intro U r Y h k t
  have q := polar_projection_cost (of (slabQuantize Q))
    _ (polar_integrated_project p v s odd L ξ) u (oddSymbol (bareFramePolar Q))
  have j : hsDistance Y D≤2*a+a :=
    (hs_distance_triangle Y (packetOdd Y) D).trans
      (add_le_add (q.trans (mul_le_mul_of_nonneg_left h.le (by norm_num))) k.le)
  have e' := (short_read_hs p v s hn hb ξ Y D).trans
    ((mul_le_mul_of_nonneg_left j (short_source_cost_nonneg _ _)).trans b)
  have h' := dist_triangle w (r (fourthWick U Y)) (r (fourthWick U D))
  simp only [dist_eq_norm] at h'
  exact h'.trans_lt ((add_lt_add_of_lt_of_le t e').trans_eq (add_halves δ))

end
end SlabHeat3D
