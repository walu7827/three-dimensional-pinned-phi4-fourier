import SlabHeat3D.HaarScalarKernel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open Complex
/-- In (79) each end of a position line contributes one inverse frequency.
The resulting amplitude is the reciprocal of the squared frequency. -/
def bareEnergyAmplitude (ν : ℝ) : AngleTripleFn := fun t x y => (angleEnergy (ν^2) t x y)⁻¹

theorem bare_energy_strip (hν : 0<ν) :
    ∃ r : ℝ,0<r ∧ TripleStrip r r⁻¹ (bareEnergyAmplitude ν) := by
  obtain ⟨r,rp,tube⟩ := uniform_angular_tube (D:=ν^2) (sq_pos_of_pos hν) (by norm_num : (1:ℝ)<2)
  have b (t x y : ℂ) (ht : |t.im|≤r) (hx : |x.im|≤r) (hy : |y.im|≤r) :
      angleEnergy (ν^2) t x y≠0 ∧ ‖bareEnergyAmplitude ν t x y‖≤r⁻¹ := by
    let u := anglePoint t.re x.re y.re
    let v : ThreeAngles := (t.im*Complex.I,x.im*Complex.I,y.im*Complex.I)
    have hv : ‖v‖≤r := by
      simp only [v,norm_prod_le_iff,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact ⟨ht,hx,hy⟩
    have e : shiftedEnergy (ν^2) u v=angleEnergy (ν^2) t x y := by
      simp only [u,v,shiftedEnergy,anglePoint,angleEnergy,shifted_pair_cos,Complex.re_add_im]
    have a := (tube (ν^2) ⟨le_rfl,le_rfl⟩ 1 (by simp) u (angle_point_unit ..) v hv).2.1
    rw [e] at a
    exact ⟨norm_pos_iff.mp (rp.trans_le a),by rw [bareEnergyAmplitude,norm_inv]; simpa only [one_div] using one_div_le_one_div_of_le rp a⟩
  refine ⟨r,rp,⟨?_,?_,?_⟩⟩
  · intro x y hx hy
    refine ⟨fun z => by simp only [bareEnergyAmplitude,angleEnergy,Complex.cos_add_two_pi],
      fun z hz => ?_,fun z hz => (b z x y hz hx hy).2⟩
    exact DifferentiableAt.inv (h:=fun z => angleEnergy (ν^2) z x y)
      (by unfold angleEnergy; fun_prop) (b z x y hz hx hy).1
  · intro t y ht hy
    refine ⟨fun z => by simp only [bareEnergyAmplitude,angleEnergy,Complex.cos_add_two_pi],
      fun z hz => ?_,fun z hz => (b t z y ht hz hy).2⟩
    exact DifferentiableAt.inv (h:=fun z => angleEnergy (ν^2) t z y)
      (by unfold angleEnergy; fun_prop) (b t z y ht hz hy).1
  · intro t x ht hx
    refine ⟨fun z => by simp only [bareEnergyAmplitude,angleEnergy,Complex.cos_add_two_pi],
      fun z hz => ?_,fun z hz => (b t x z ht hx hz).2⟩
    exact DifferentiableAt.inv (h:=angleEnergy (ν^2) t x)
      (by unfold angleEnergy; fun_prop) (b t x z ht hx hz).1

end
end SlabHeat3D
