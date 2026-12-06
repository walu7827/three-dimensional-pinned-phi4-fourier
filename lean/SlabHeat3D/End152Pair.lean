import SlabHeat3D.End152Delay
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

/-- Apply the mirror projection and pair with the actual finite-board source.
Both operations are complex linear, including the momentum reversal. -/
def endpointMap152 (hn : 0<n) (t : ℝ) : (J × J → ℂ) →ₗ[ℂ] ℂ where
  toFun x := truePair ν 1 ε (wick152 U (odd152 (flat152 x))) t
  map_add' x y := by
    have e : odd152 (flat152 (x+y))=odd152 (flat152 x)+odd152 (flat152 y) := by
      ext i j
      simp only [odd152,flat152,of_apply,packetOdd,packetSym,Pi.add_apply,Matrix.add_apply]
      ring
    rw [e,wick152_add]
    simp only [truePair,Pi.add_apply,mul_add]
    exact integral_add
      (true_pair_integrable p zero_le_one a hn (phase_polys_growth (wick152_poly p a s _)) t)
      (true_pair_integrable p zero_le_one a hn (phase_polys_growth (wick152_poly p a s _)) t)
  map_smul' c x := by
    have e : odd152 (flat152 (c • x))=c • odd152 (flat152 x) := by
      ext i j
      simp only [odd152,flat152,of_apply,packetOdd,packetSym,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [e,wick152_scale]
    simp only [truePair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ c,integral_const_mul]

def testQ152 (A : Mat) (T ξ : ℝ) :=
  wick152 U (odd152 (rawQ152 p a s A T ξ))

def end152 (A : ℝ → Mat) (T η : ℝ) :=
  portPhase (η/n) T*truePair ν 1 ε (testQ152 p a s (A η) T (η/n)) T/(Vol:ℂ)

theorem end152_zero (hn : 0<n) {T : ℝ} (A : ℝ → Mat)
    (late : ∀ b e,LatePhaseZero (fun _ => 1) n T (fun η => A η b e)) :
    Integrable (end152 p a s A T) ∧ (∫ η,end152 p a s A T η)=0 := by
  let f := fun η (j : J × J) => rawQ152 p a s (A η) T (η/n) j.1 j.2
  have h : LatePhaseZero (fun _ => 1) n T
      (fun η => truePair ν 1 ε (testQ152 p a s (A η) T (η/n)) T) :=
    late_linear (f:=f) (fun j => rawQ152_late p a s A late j.1 j.2) (endpointMap152 p a s hn T)
  have i := h.integrable
  have z := h.zero T le_rfl
  simp only [one_mul] at i z
  exact ⟨(phase_integrable i n T).div_const _,by unfold end152; rw [integral_div,z,zero_div]⟩

end
end SlabHeat3D.EulerSum
