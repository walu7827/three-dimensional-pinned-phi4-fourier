import SlabHeat3D.BulkPacketLimit
import SlabHeat3D.PhysicalPacketClass
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hm : Tendsto m atTop atTop)
variable {ν A H : ℝ} (hν : 0<ν) (x : ∀ n,InputBoard ν A H n (m n))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν
  (by norm_num : (0:ℝ)≤1) (InputBoard.he (x n)) (InputBoard.hs (x n)))
include hg hm


/-- R13 §2, first substitution in the proof of (113). A single sequence
is chosen from the test, before the flight time and Fourier parameter.
The original input is the Hessian in packetTest and packet_bulk_input. -/
theorem physical_packet_replacement (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ T : ℕ → ScalarPolynomialData,
      Tendsto (fun j => comparisonClass (T j)) atTop (𝓝 (symbolClass f)) ∧
      Tendsto (fun j => reverseClass (comparisonClass (T j))) atTop
        (𝓝 (reverseClass (symbolClass f))) ∧
      (∀ a : ℝ,0≤a → Tendsto (fun j => limsup (fun n : ℕ =>
        hsDistance (transportedHessian (U n) (packetHessian (wrappedWindow g n) f) (n*a))
          (transportedHessian (U n) (oddTranslation (T j)) (n*a))) atTop) atTop (𝓝 0)) ∧
      (∀ B : ℝ,0≤B → ∀ η : ℝ,Tendsto (fun j => limsup (fun n : ℕ =>
        hsDistance (bulkHessian (U n) (packetHessian (wrappedWindow g n) f) B (η/n))
          (bulkHessian (U n) (oddTranslation (T j)) B (η/n))) atTop) atTop (𝓝 0)) := by
  obtain ⟨T,h,p,r,_⟩ := projected_symbol_limit g hg hm (symbolClass f)
  have e : oddClass (symbolClass f)=symbolClass f := by
    rw [←odd_class_eq]
    apply Lp.ext
    filter_upwards [symbol_class_ae (continuousOdd f),symbol_class_ae f,frame_interior] with q l u k
    rw [l,u]
    change (f (framePoint q)-f (reflectWave (framePoint q)))/2=f (framePoint q)
    rw [hf (framePoint q) (Ioo_subset_Icc_self k.1)]
    ring
  rw [e] at p r
  refine ⟨T,p,r,?_,?_⟩
  · intro a ha
    apply (transported_packet_limit g hg hm hν x _ T h
      (t:=fun n => (n:ℝ)*a) (fun _ => by positivity)).congr
    intro j
    apply limsup_congr
    filter_upwards [wrapped_unit g hg] with n hn
    rw [physical_packet_class hn f hf]
  · intro B hb η
    apply (bulk_packet_limit g hg hm hν x _ T h hb (fun n => η/n)).congr
    intro j
    apply limsup_congr
    filter_upwards [wrapped_unit g hg] with n hn
    rw [physical_packet_class hn f hf]

end
end SlabHeat3D
