import SlabHeat3D.PhysicalImpact
import SlabHeat3D.FacePacketTransfer
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

local notation "Z" => Site n M
local notation "E" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
variable (U : Matrix (Site n M) (Site n M) ℝ)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "A" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "K" => physicalHartree n M hν unitSpring he hs

theorem slab_evolution_restart (x : E → ℂ) (t b : ℝ) :
    slabEvolution U (t+b) x=slabEvolution U t (slabEvolution U b x) := by
  funext i
  rw [add_comm]
  simp only [slabEvolution,coefficient_entry_add,Complex.ofReal_sum,Complex.ofReal_mul,
    mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

private theorem shifted_test (x : E → ℂ) (ξ t b : ℝ) (i : E) :
    portTest (fullFaceTrace U) signedPorts 0 0 ξ (Pi.single i 1) x (t+b)=
      portPhase ξ b*portTest (fullFaceTrace U) signedPorts b 0 ξ (Pi.single i 1)
        (slabEvolution U b x) t := by
  have e : complexTrace (fullFaceTrace U) x (t+b)=
      complexTrace (fullFaceTrace U) (slabEvolution U b x) t := by
    funext o
    exact congrFun (slab_evolution_restart U x t b) (faceIndex o)
  have a : portPhase ξ (t+b)=portPhase ξ b*portPhase ξ t := by
    unfold portPhase
    rw [←Complex.exp_add,mul_add,Complex.ofReal_add,add_mul,add_comm]
  simp only [portTest,add_zero,e,a,mul_assoc]

/-- The last segment of (44) is a delayed two-face kernel applied to
the surviving state. Only the input signal is restarted. -/
theorem signed_read_tail (x : E → ℂ) (ξ : ℝ) {b : ℝ} (hb : 0≤b) :
    cLength (signedRead A x ξ (Set.Ioi b))≤(1/2)*cLength (slabEvolution A b x) := by
  have h := full_face_energy (n:=n) (M:=M) hν unitSpring he hs
  let G := portKernel (fullFaceTrace A) signedPorts b 0 ξ
  let y := slabEvolution A b x
  have e : signedRead A x ξ (Set.Ioi b)=portPhase ξ b • (fun i => ∑ j,G i j*y j) := by
    funext i
    have u := (measurePreserving_add_right volume b).setIntegral_preimage_emb
      (Homeomorph.addRight b).measurableEmbedding
      (portTest (fullFaceTrace A) signedPorts 0 0 ξ (Pi.single i 1) x) (Set.Ioi b)
    rw [show (fun t => t+b) ⁻¹' Set.Ioi b=Set.Ioi 0 by ext; simp] at u
    rw [signedRead,←u,Pi.smul_apply,smul_eq_mul]
    simp_rw [shifted_test,integral_const_mul]
    congr 1
    simpa [G,cPair,Pi.single_apply,ite_mul] using
      (h.kernel_test (signed_ports_bound M) hb le_rfl ξ (Pi.single i 1) y).symm
  rw [e,coeff_smul,port_phase_unit,one_mul]
  exact packet_action_bound (h.kernel_bound (signed_ports_bound M) hb le_rfl ξ) y

end
end SlabHeat3D
