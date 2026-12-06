import SlabHeat3D.CenteredRead
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs U
local notation "vH" => hartreeProfile n M hν oneSpring he hs
open ProbabilityTheory
local notation "TG" => Function.HasTemperateGrowth
local notation "D" => decodeEnergy U⁻¹
local notation "qrow" => (fun i : I => energyTestRow U (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))

def contactPair (W : Root) (v w : J → ℝ) (t : ℝ) :=
  ∑ o : BathPort M,(readPorts (oneStateFlow W t v) o:ℂ)*faceSign o*
    (readPorts (oneStateFlow W t w) o:ℂ)

theorem contact_pair_hessian (W : Root) (v w : J → ℝ) (t : ℝ) :
    contactPair W v w t=∑ a,∑ b,faceTimeHessian W t a b*(v a:ℂ)*(w b:ℂ) := by
  simp only [contactPair,←full_face_action,traceSum,Complex.ofReal_sum,Complex.ofReal_mul,
    faceTimeHessian,signed_ports_pair,faceSign]
  simp only [sum_mul]
  simp only [mul_sum]
  conv_rhs =>
    arg 2; ext a
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun o _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem contact_source_pair {t : ℝ} (ht : 0≤t) (v w : J → ℝ) :
    (∫ x,((chartRead U v x*chartRead U w x-v ⬝ᵥ w:ℝ):ℂ)*recordSource U t x ∂ρ)=
      contactPair U v w t := by
  let f := fun x => chartRead U v x*chartRead U w x-v ⬝ᵥ w
  let H := faceTimeHessian U t
  have m : TG f := ((chartRead U v).hasTemperateGrowth.mul
    (chartRead U w).hasTemperateGrowth).sub (Function.HasTemperateGrowth.const _)
  have i (a b : J) : Integrable (fun x => H a b*((f x*centeredEntry U a b x:ℝ):ℂ)) ρ :=
    (harmonic_integrable hν oneSpring he hs
      (m.mul (entry_step hν he hs w a b).growth)).ofReal.const_mul _
  have e (x : Ph) : (f x:ℂ)*recordSource U t x=
      (1/2:ℂ)*∑ a,∑ b,H a b*((f x*centeredEntry U a b x:ℝ):ℂ) := by
    rw [recordSource,harmonic_sigma_transition hν oneSpring he hs ht,wickTwo,mul_left_comm]
    congr 1
    simp only [mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    by_cases h : a=b <;> simp [centeredEntry,H,h] <;> ring
  change (∫ x,(f x:ℂ)*recordSource U t x ∂ρ)=_
  simp_rw [e]
  rw [integral_const_mul,integral_finset_sum _ (fun a _ =>
    integrable_finset_sum _ (fun b _ => i a b))]
  have j (a : J) : (∫ x,∑ b,H a b*((f x*centeredEntry U a b x:ℝ):ℂ) ∂ρ)=
      ∑ b,H a b*((w a*v b+w b*v a:ℝ):ℂ) := by
    rw [integral_finset_sum _ (fun b _ => i a b)]
    apply sum_congr rfl; intro b _
    rw [integral_const_mul,integral_complex_ofReal]
    exact congrArg (fun r : ℝ => H a b*(r:ℂ)) (centered_entry_pair hν he hs v w a b)
  simp_rw [j]
  have s (a b : J) : H a b=H b a := by
    unfold H faceTimeHessian
    rw [signed_ports_pair,signed_ports_pair]
    exact sum_congr rfl fun o _ => by ring
  push_cast
  simp only [mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun a b => H a b*((w a:ℂ)*v b)),contact_pair_hessian]
  have p : (∑ a,∑ b,H b a*((w b:ℂ)*v a))=∑ a,∑ b,H a b*((w b:ℂ)*v a) :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [s b a]
  rw [p]
  rw [show (∑ a,∑ b,faceTimeHessian U t a b*(v a:ℂ)*(w b:ℂ))=
    ∑ a,∑ b,H a b*((w b:ℂ)*v a) from
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => by unfold H; ring]
  ring

end
end SlabHeat3D
