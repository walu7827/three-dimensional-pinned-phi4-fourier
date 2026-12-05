import SlabHeat3D.ForwardImage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Reverse the normal envelope exactly when the image parity is odd.
On Schwartz space the square of the Fourier transform implements x ↦ -x. -/
def returnEnvelope (j : ℕ) (g : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  if (-1:ℝ)^j=1 then g else 𝓕 (𝓕 g)

private theorem twice_transform (g : 𝓢(ℝ,ℂ)) (x : ℝ) : 𝓕 (𝓕 g) x=g (-x) := by
  have e := congrArg (fun f : 𝓢(ℝ,ℂ) => f (-x)) (FourierTransform.fourierInv_fourier_eq (F:=𝓢(ℝ,ℂ)) g)
  change 𝓕 (𝓕 g) (- -x)=g (-x) at e
  simpa only [neg_neg] using e

theorem return_envelope_apply (j : ℕ) (g : 𝓢(ℝ,ℂ)) (x : ℝ) :
    returnEnvelope j g x=g ((-1:ℝ)^j*x) := by
  rcases neg_one_pow_eq_or ℝ j with e|e
  · simp [returnEnvelope,e]
  · norm_num [returnEnvelope,e,twice_transform]

theorem return_envelope_twice (j : ℕ) (g : 𝓢(ℝ,ℂ)) :
    returnEnvelope j (returnEnvelope j g)=g := by
  ext x
  rw [return_envelope_apply,return_envelope_apply]
  rcases neg_one_pow_eq_or ℝ j with e|e <;> simp [e]

theorem return_envelope_support (j : ℕ) {g : 𝓢(ℝ,ℂ)}
    (hg : HasCompactSupport (fun x : ℝ => 𝓕 g x)) :
    HasCompactSupport (fun x : ℝ => 𝓕 (returnEnvelope j g) x) := by
  unfold returnEnvelope
  split
  · exact hg
  · simp_rw [twice_transform (𝓕 g)]
    exact hg.comp_homeomorph (Homeomorph.neg ℝ)

theorem return_envelope_unit (j : ℕ) {g : 𝓢(ℝ,ℂ)} (h : (∫ x,‖g x‖^2)=1) :
    (∫ x,‖returnEnvelope j g x‖^2)=1 := by
  simp_rw [return_envelope_apply]
  rcases neg_one_pow_eq_or ℝ j with e|e
  · simpa only [e,one_mul] using h
  · simp only [e,neg_one_mul]
    exact (integral_neg_eq_self (fun x => ‖g x‖^2) volume).trans h

def returnFlight (P : FlightData n) (j : ℕ) (t : ℝ) : FlightData n :=
  ⟨P.d,!P.s,(-1)^j*P.k,flightCenter P j t,returnEnvelope j P.g⟩

end
end SlabHeat3D
