import SlabHeat3D.Crossing230Packet
import SlabHeat3D.FacePacketTransfer
import SlabHeat3D.FaceHistory
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {n M : ℕ} [NeZero M] {ν ε : ℝ}
variable (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Q" => (fun x : Phase n M => (sigma (Prod.snd x):ℂ))

/-- R25 (230), restoring the two velocity reversals in energy coordinates. -/
def covariance230 (V : Mat) (t : ℝ) (i j : J) : ℂ :=
  (momentumSign i:ℂ)*(momentumSign j:ℂ)*bracket230 V t i j

theorem covariance_bound230 (t : ℝ) : PairBound (covariance230 W t) (1/2) := by
  intro x y
  have e : cPair (covariance230 W t) x y=cPair (bracket230 W t) (turnEnergy x) (turnEnergy y) := by
    unfold cPair
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    unfold covariance230 turnEnergy
    ring
  rw [e]
  simpa only [turn_length] using bracket_bound230 p a s t (turnEnergy x) (turnEnergy y)

theorem covariance_turn230 (V : Mat) (t : ℝ) (u : Fin (n+1) → ℂ) (r : Fin (n+1))
    (b : Face M) (w : Bool) (k : WaveCircle) (f : ℂ) :
    cLength (packetResidual (covariance230 V t) f (slabPacket u ((r,b,w),k))) =
    cLength (packetResidual (bracket230 V t) f (slabPacket u ((r,b,!w),k))) := by
  have e (i : J) : slabPacket u ((r,b,!w),k) i =
      (momentumSign i:ℂ)*slabPacket u ((r,b,w),k) i := by
    cases i <;> cases w <;> simp [slabPacket,energyPolar,packetMomentum,momentumSign,neg_div]
  rw [←turn_length (packetResidual (covariance230 V t) _ _)]
  congr 1
  funext i
  simp only [packetResidual,turnEnergy,covariance230,e,mul_sub,mul_sum]
  have h : (momentumSign i:ℂ)^2=1 := by cases i <;> simp [momentumSign]
  congr 1
  · apply sum_congr rfl
    intro j _
    linear_combination ((momentumSign j:ℂ)*bracket230 V t i j*slabPacket u ((r,b,w),k) j)*h
  · ring

theorem count230 {D X T k ℓ : ℝ} {w : Bool} {L : ℕ} (hd : 0<D) (hk : Real.sin k≠0)
    (hl : 0<ℓ) (gap : rayGap D X T w k L ∈ Set.Ioo (0:ℝ) 1) :
    rayRead D X ℓ k w (fun d => hitBy d (ℓ*T))=
      ∑ i ∈ Finset.range L,impactTerm D X ℓ k 0 1 w i := by
  have v := normal_travel_pos hd hk
  have cutoff (i : ℕ) : ℓ*impactTime D X w k i ≤ ℓ*T ↔ i<L := by
    rw [mul_le_mul_iff_right₀ hl,impactTime,div_le_iff₀ v,mul_comm T]
    have h := gap.1
    have j := gap.2
    unfold rayGap at h j
    constructor
    · intro e
      by_contra! a
      linarith [(Nat.cast_le.mpr a : (L:ℝ) ≤ (i:ℝ))]
    · intro a
      have b : (i:ℝ)+1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt a
      linarith
  rw [rayRead,tsum_eq_sum (s:=Finset.range L)]
  · apply sum_congr rfl
    intro i hi
    simp [hitBy,(cutoff i).mpr (Finset.mem_range.mp hi),impactTerm,impactFactor,hitMass,portPhase]
  · intro i hi
    simp [hitBy,cutoff,show ¬i<L from mt Finset.mem_range.mpr hi]

end
end SlabHeat3D
