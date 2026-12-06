import SlabHeat3D.Parts44Drift
import SlabHeat3D.Parts44Inputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Δ" => Matrix.of (delta44 U ν ε)

/-- The differentiated physical diagonal in (126), in precisely the
coordinates of (93). Restore ε² before taking any norm. -/
theorem parts44_diagonal (hp : 0<ε) (X Y : Mat) (i : S) :
    innerPair44 (driftPair44 U Δ) (chartRows44 U X) (chartRows44 U Y) i=
      (ε:ℂ)^2*(X*energyPair44 U ν ε*Yᵀ) (.inl i) (.inl i) := by
  have e : X*energyPair44 U ν ε*Yᵀ=
      (X*complexChart U)*driftPair44 U (scaledGap44 U ν ε)*(Y*complexChart U)ᵀ := by
    simp only [energyPair44,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [e,scaledGap44_restore p a s hp]
  have w (D : Mat) (c : ℂ) : driftPair44 U (c • D)=c • driftPair44 U D := by
    simp only [driftPair44,Matrix.mul_smul,Matrix.smul_mul,smul_add]
  rw [w]
  unfold chartRows44
  generalize X*complexChart U = P
  generalize Y*complexChart U = Q
  simp only [innerPair44,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.transpose_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The remaining product costs a bounded operator on site RMS. -/
theorem parts44_read (hp : 0<ε) {A : Mat} {K t : ℝ} (k : 0≤K) (h : PairBound A K)
    (ht : 0≤t) (j r z : Fin 4) (Y : Mat)
    (hy : native44 U A t z=chartRows44 U (Y*evolutionMatrix U t)) :
    siteRMS44 (fun l => primitive44 U (driftPair44 U Δ) A j r 0 z l t)≤
      ε^2*longRows44 ν K^4*
        rms44 (pairBoard44 U t (complexChart U⁻¹) Y (energyPair44 U ν ε)) := by
  refine (product44_rms p a s k h ht _ j r 0 z).trans_eq ?_
  rw [(transfer44_rows p a s A t).1,hy]
  simp only [siteRMS44,funext (parts44_diagonal p a s hp
    (complexChart U⁻¹*evolutionMatrix U t) (Y*evolutionMatrix U t)),
    length_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,rms44,pairBoard44]
  ring

theorem parts44_reads (hp : 0<ε) {A : Mat} {K t : ℝ} (k : 0≤K) (h : PairBound A K)
    (ht : 0≤t) :
    let f := primitive44 U (driftPair44 U Δ) A
    let b := fun Y => ε^2*longRows44 ν K^4*
      rms44 (pairBoard44 U t (complexChart U⁻¹) Y (energyPair44 U ν ε))
    siteRMS44 (fun l => f 0 0 0 3 l t)≤b (moveRows44 A) ∧
    siteRMS44 (fun l => f 0 3 0 0 l t)≤b (complexChart U⁻¹) :=
  ⟨parts44_read p a s hp k h ht 0 0 3 _ (transfer44_rows p a s A t).2,
    parts44_read p a s hp k h ht 0 3 0 _ (transfer44_rows p a s A t).1⟩

end
end SlabHeat3D.EulerSum
