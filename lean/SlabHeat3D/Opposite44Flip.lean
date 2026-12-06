import SlabHeat3D.Opposite44Flight
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]

variable {κ : Type} [Fintype κ] (F : κ → SlabMode)

/-- The energy-coordinate symbol in R14 §4 has equal off-diagonal
entries and vanishing diagonal in the position/momentum basis. -/
def swaps44 : Prop := ∀ x : PacketPoint,
  slabSymbol F x false false=0 ∧ slabSymbol F x true true=0 ∧
  slabSymbol F x true false=slabSymbol F x false true

def flipFactor44 (x : PacketPoint) (s : Bool) :=
  slabSymbol F x false true*(if s then -Complex.I else Complex.I)

theorem flip44_polar (swap : swaps44 F) (x : PacketPoint) (s i : Bool) :
    (∑ j,slabSymbol F x i j*energyPolar s j)=flipFactor44 F x s*energyPolar (!s) i := by
  obtain ⟨a,b,c⟩ := swap x
  cases s <;> cases i <;> simp [energyPolar,flipFactor44,a,b,c] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq]

theorem flip44_packet (swap : swaps44 F) (x : PacketPoint) (u : Fin (n+1) → ℂ)
    (r : Fin (n+1)) (p : Face M) (s : Bool) (k : WaveCircle) :
    symbolPacket u ((r,p,s),k) (slabSymbol F x)=
      flipFactor44 F x s • slabPacket u ((r,p,!s),k) := by
  funext i
  simp only [symbolPacket,spatialLift,flip44_polar F swap,slabPacket,Pi.smul_apply,smul_eq_mul]
  ring

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem flip44_limit (swap : swaps44 F) (g : 𝓢(ℝ,ℂ)) (hn : (∫ x,‖g x‖^2)=1)
    {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1) {r : ∀ n,Fin (n+1)}
    (hr : Tendsto (fun n : ℕ => ((r n).val:ℝ)/n) atTop (𝓝 X))
    {p : ∀ n,Face (m n)} {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z)) (s : Bool) (k : WaveCircle) :
    Tendsto (fun n => cLength
      (modeRead44 F (slabPacket (wrappedWindow g n) ((r n,p n,s),k))-
        flipFactor44 F (X,k,y,z) s • slabPacket (wrappedWindow g n) ((r n,p n,!s),k)))
      atTop (𝓝 0) := by
  have h := polynomial_packet_limit g hn hx hr hy hz s k F
  simp_rw [flip44_packet F swap] at h
  exact h

end
end SlabHeat3D.EulerSum
