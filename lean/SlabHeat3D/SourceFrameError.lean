import SlabHeat3D.SourceFaceFrame
import SlabHeat3D.HistoryMeasurable
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

theorem source_label_measurable (s : Bool) : Measurable (fun q => frameLabel n M q s) :=
  ((frame_address_measurable (n:=n) (M:=M)).fst.prodMk
    ((frame_address_measurable (n:=n) (M:=M)).snd.prodMk measurable_const)).prodMk measurable_fst

theorem source_symbol_measurable {ν : ℝ} (hν : 0<ν) (ℓ η : ℝ) (s : Bool) :
    Measurable (fun q => faceImpactSymbol ν ℓ η ℓ (framePoint q) s) := by
  have p : Measurable framePoint := by unfold framePoint; fun_prop
  have a := face_read_measurable hν ℓ p.fst p.snd s (F:=fun _ => portPhase (η/ℓ))
    ((port_phase_cont _).measurable.comp measurable_snd) (fun _ t => (port_phase_unit _ t).le)
  simpa only [face_read_phase] using a

/-- Squared frame discrepancy from the two limiting branches. It will
be estimated by the two sides of the polynomial comparison (51). -/
def sourceFrameError (u : N → ℂ) (A : J → J → ℂ) (F : PacketPoint → Bool → ℂ)
    (q : FrameSpace) :=
  ∑ s,cMass (packetResidual A (F (framePoint q) s) (slabPacket u (frameLabel n M q s)))

theorem source_error_nonneg (u : N → ℂ) (A : J → J → ℂ) (F : PacketPoint → Bool → ℂ)
    (q : FrameSpace) : 0≤sourceFrameError u A F q :=
  sum_nonneg fun _ _ => c_mass_nonneg _

theorem source_error_measurable {ν : ℝ} (hν : 0<ν) (ℓ η : ℝ)
    (u : N → ℂ) (A : J → J → ℂ) :
    Measurable (sourceFrameError u A (faceImpactSymbol ν ℓ η ℓ)) := by
  apply Finset.measurable_sum
  intro s _
  apply Finset.measurable_sum
  intro i _
  have a := source_label_measurable (n:=n) (M:=M) s
  exact (((packet_row_cont u (A i)).measurable.comp a).sub
    ((source_symbol_measurable hν ℓ η s).mul ((packet_continuous u i).measurable.comp a))).norm.pow_const 2

theorem source_error_bound {ν : ℝ} (hν : 0<ν) (ℓ η : ℝ) {u : N → ℂ} (hu : cMass u=1)
    (A : J → J → ℂ) {C : ℝ}
    (h : ∀ v,cLength (fun i => ∑ j,A i j*v j)≤C*cLength v) (q : FrameSpace) :
    sourceFrameError u A (faceImpactSymbol ν ℓ η ℓ) q≤2*(C+1/2)^2 := by
  refine (sum_le_sum (g:=fun _ => (C+1/2)^2) (fun s _ => ?_)).trans_eq (by simp [two_mul])
  let v := slabPacket u (frameLabel n M q s)
  have a : cLength v=1 := by unfold cLength v; rw [packet_unit hu,Real.sqrt_one]
  rw [←c_length_sq]
  apply pow_le_pow_left₀ (coeff_nonneg _)
  refine (coeff_sub (fun i => ∑ j,A i j*v j) (faceImpactSymbol ν ℓ η ℓ (framePoint q) s • v)).trans ?_
  rw [coeff_smul,a,mul_one]
  exact add_le_add (by simpa only [a,mul_one] using h v) (face_impact_bound hν _ _ _ _ _)

theorem source_error_split (u : N → ℂ) (A P : J → J → ℂ) (F : PacketPoint → Bool → ℂ)
    (q : FrameSpace) :
    sourceFrameError u A F q≤2*frameMass u (fun i j => A i j-P i j) q+2*sourceFrameError u P F q := by
  unfold sourceFrameError frameMass
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  let v := slabPacket u (frameLabel n M q s)
  let a := fun i => packetRow u (fun j => A i j-P i j) (frameLabel n M q s)
  let b := packetResidual P (F (framePoint q) s) v
  have e : packetResidual A (F (framePoint q) s) v=a+b := by
    funext i
    simp only [a,b,v,Pi.add_apply,packetResidual,packetRow,sub_mul,sum_sub_distrib]
    ring
  change cMass (packetResidual A _ v)≤2*cMass a+2*cMass b
  rw [e,←c_length_sq,←c_length_sq,←c_length_sq]
  nlinarith only [pow_le_pow_left₀ (coeff_nonneg _) (coeff_add a b) 2,
    sq_nonneg (cLength a-cLength b)]

end
end SlabHeat3D
