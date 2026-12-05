import SlabHeat3D.ResponseDerivative
import SlabHeat3D.ResponsePacket
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ B : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

local notation "μ" => cellLaw.prod waveLaw

/-- Bilinear dX dk pairing and the frequency read of dh in R13 §5. -/
def responsePair (f y : H) := ∫ x,f x*y x ∂μ

def responseTransform (ℓ B η : ℝ) (v : ℝ → H) (f : H) :=
  ∫ b in Ioc 0 (ℓ*B),portPhase (η/ℓ) b*responsePair f (v b)

include hn in
theorem response_velocity_pair (u : N → ℂ) (f : H) (b : ℝ) :
    responsePair f (responseVelocity (M:=M) (ℓ:=ℓ) p he s u b)=
      responseRate ν e ℓ (fourthWick W (responseMatrix u f)) b :=
  (response_riesz_pair _ _).trans (response_rate_dual_apply p he s hn u b f)

include hn in
theorem response_transform_eq (hl : 0<ℓ) (hb : 0≤B) (u : N → ℂ) (η : ℝ) (f : H) :
    sourceRead ν 1 e (B*n) (η/n) (fourthWick W (responseMatrix u f))=
      responseTransform ℓ B η (responseVelocity (M:=M) (ℓ:=ℓ) p he s u) f := by
  have t := mul_nonneg hl.le hb
  have a := response_clock p he hn hl t η
    (temperate_complex_mem p zero_le_one he
      (energy_tensor_growth W (referenceGibbs W) (halfSlots (responseMatrix u f))))
  rw [show (n:ℝ)*(ℓ*B)/ℓ=B*n by field_simp,
    intervalIntegral.integral_of_le t] at a
  unfold responseTransform
  simp_rw [response_velocity_pair p he s hn]
  exact a

/-- One board, one response, valid for all times and all L² symbols. -/
def IsSlabResponse (U : Matrix (Site n M) (Site n M) ℝ) (ν e ℓ : ℝ)
    (u : N → ℂ) (h v : ℝ → H) : Prop :=
  h 0=0 ∧ ContinuousOn h (Ici 0) ∧ Continuous v ∧
  (∀ b,0≤b → HasDerivWithinAt h (v b) (Ici 0) b) ∧
  (∀ a b : ℝ,0≤a → 0≤b → ‖h b-h a‖≤responseCost ν ℓ*Real.sqrt |b-a|) ∧
  (∀ b : ℝ,0≤b → ∀ f,responsePair f (h b)=
    responseAtTest ν e ℓ (fourthWick U (responseMatrix u f)) b) ∧
  (∀ b : ℝ,∀ f,responsePair f (v b)=responseRate ν e ℓ (fourthWick U (responseMatrix u f)) b)

theorem slab_response (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1) :
    IsSlabResponse W ν e ℓ u (responseVector (M:=M) p he s hn hl hu)
      (responseVelocity (M:=M) (ℓ:=ℓ) p he s u) :=
  ⟨response_vector_zero p he s hn hl hu,response_vector_cont p he s hn hl hu,
    response_velocity_cont p he s hn u,fun _ => response_vector_deriv p he s hn hl hu,
    fun _ _ => response_vector_gap p he s hn hl hu,fun _ => response_vector_pair p he s hn hl hu,
    fun b f => response_velocity_pair p he s hn u f b⟩

end
end SlabHeat3D
