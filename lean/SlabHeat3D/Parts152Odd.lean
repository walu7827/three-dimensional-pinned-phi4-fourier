import SlabHeat3D.Parts152Chart
import SlabHeat3D.Parts152Estimate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

def odd152 (X : Mat) : Mat := Matrix.of (packetOdd X)

theorem odd152_size (X : Mat) : size44 (odd152 X)≤size44 X := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sq_le_sq₀ (row_hs_nonneg _) (row_hs_nonneg _)).mp
  rw [row_hs_sq,row_hs_sq]
  exact packet_odd_hs X

omit [NeZero M] in
theorem chart152_mirror (W : Root) (h : W.submatrix mirrorSite mirrorSite=W) :
    (complexChart W).submatrix packetMirror packetMirror=complexChart W := by
  have e (i j) : W (mirrorSite i) (mirrorSite j)=W i j := congrFun (congrFun h i) j
  ext i j
  cases i <;> cases j <;> simp [complexChart,chartEntry,packetMirror,e]

theorem inverse152_mirror :
    (complexChart U⁻¹).submatrix packetMirror packetMirror=complexChart U⁻¹ := by
  apply chart152_mirror
  have h := inv_submatrix_equiv U mirrorSite mirrorSite
  rw [energy_root_mirror p zero_le_one a s] at h
  exact h.symm

open private drift_reflection from SlabHeat3D.SourceMirror

theorem odd152_generator (X : Mat) :
    generator152 U (odd152 X)=odd152 (generator152 U X) := by
  apply polar_action_project
  have h : ((energyDriftMatrix U).map Complex.ofReal).submatrix packetMirror packetMirror=
      (energyDriftMatrix U).map Complex.ofReal := by
    ext i j
    exact congrArg Complex.ofReal (drift_reflection p a s i j)
  unfold drift44
  rw [←submatrix_mul_equiv _ _ packetMirror packetMirror packetMirror,
    ←submatrix_mul_equiv _ _ packetMirror packetMirror packetMirror,
    inverse152_mirror p a s,h,chart152_mirror U (energy_root_mirror p zero_le_one a s)]

theorem r17_152_odd (hp : 0<ε) (A : Mat) (v w y z : Fin 4) {L T : ℝ} (u : L≤T) (ξ : ℝ) :
    let Q := odd152 (q152 U K Δ ε A v w y z L T ξ)
    odd152 (pair152 U (gibbs n M ν 1 ε) A v w y z L T ξ)=
      generator152 U Q+((ξ:ℂ)*Complex.I) • Q+
        odd152 (error152 U K Δ ε A v w y z L T ξ) := by
  dsimp only
  rw [odd152_generator,r17_152_pair p a s hp A v w y z u ξ]
  ext i j
  simp only [odd152,of_apply,packetOdd,packetSym,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end
end SlabHeat3D.EulerSum
