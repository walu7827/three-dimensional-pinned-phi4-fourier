import SlabHeat3D.BareFrameDiagonal
import SlabHeat3D.ShortReadHS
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

local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ
variable {ε B : ℝ} (p : 0<ν) (he : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

/-- The finite-board remainder keeps the full matrix and subtracts
exactly its R12 quantized diagonal, including the mirror projection. -/
def bareFrameRemainder (u : Fin (n+1) → ℂ) {κ : Type} [Fintype κ]
    (Q : κ → SlabMode) : Quad :=
  slabQuantize Q-packetHessian u (oddSymbol (bareFramePolar Q))

theorem bare_frame_source (hn : 0<n) (hb : 0≤B) (ξ : ℝ)
    {u : Fin (n+1) → ℂ} (hu : cMass u=1) {κ : Type} [Fintype κ]
    (Q : κ → SlabMode) (z : SymbolSpace) (v : ℂ) :
    let r := fun A : Quad => sourceRead ν 1 ε (B*n) ξ (fourthWick W A)
    ‖v+r (packetHessianL2 u z)-r (bareFrameRemainder u Q)‖≤
      ‖v-r (slabQuantize Q)‖+shortSourceCost ν B*
        (Real.sqrt 2*‖symbolClass (bareFramePolar Q)+z‖) := by
  intro r
  let a := symbolClass (bareFramePolar Q)
  let P := packetHessianL2 (M:=M) u
  have neg : r (P (-z))= -r (P z) := by
    have e : P (-z)=(-1:ℂ) • P z := by
      funext i j
      simp [P,packetHessianL2]
    unfold r
    rw [e,fourth_wick_scale,source_read_smul,neg_one_mul]
  have sub : r (bareFrameRemainder u Q)=r (slabQuantize Q)-r (P a) := by
    have e : bareFrameRemainder (M:=M) u Q=slabQuantize Q-P a := by
      unfold P a
      rw [packet_L2_continuous_input hu]
      rfl
    have w (A D : Quad) : fourthWick W (A-D)=fourthWick W A-fourthWick W D := by
      apply eq_sub_iff_add_eq.mpr
      rw [←fourth_wick_add,sub_add_cancel]
    unfold r
    rw [e,w,source_read_sub p zero_le_one he hn ξ (by positivity)
      (temperate_complex_mem p zero_le_one he (energy_tensor_growth _ _ _))
      (temperate_complex_mem p zero_le_one he (energy_tensor_growth _ _ _))]
  have h := short_read_hs p he s hn hb ξ (P a) (P (-z))
  have b := Real.sqrt_le_sqrt (packet_L2_difference (M:=M) hu a (-z))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq (norm_nonneg _),sub_neg_eq_add] at b
  have e : v+r (P z)-r (bareFrameRemainder u Q)=
      (v-r (slabQuantize Q))+(r (P a)-r (P (-z))) := by rw [sub,neg]; ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (h.trans (mul_le_mul_of_nonneg_left b (short_source_cost_nonneg _ _))))

end
end SlabHeat3D
