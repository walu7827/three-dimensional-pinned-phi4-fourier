import SlabHeat3D.End152Pair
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

/-- The reversal does not change σ. In the true Gibbs law only the signed
momentum diagonal at the two faces survives. -/
theorem initial152_trace (X : Mat) :
    truePair ν 1 ε (wick152 U X) 0=
      (1/2:ℂ)*∑ o : BathPort M,faceSign o*hessian152 U X (portLeg n o) (portLeg n o) := by
  let r := momentumReverse (n:=n) (M:=M)
  have h := momentumReverse_gibbs (n:=n) (M:=M) ν 1 ε
  have inv : Function.Involutive r := fun x => by simp [r,momentumReverse]
  let e : Phase n M ≃ᵐ Phase n M := ⟨⟨r,r,inv,inv⟩,h.measurable,h.measurable⟩
  have t := h.integral_comp (show MeasurableEmbedding r from e.measurableEmbedding)
    (fun x => (sigma x.2:ℂ)*wickTwo (hessian152 U X) (energyChart U x))
  simp only [reversed_source_even] at t
  rw [truePair,true_source_zero p zero_le_one a,wick152,fourthWick,harmonic_two_tensor p zero_le_one a s]
  exact t.trans (source_gibbs_read p a U _).2

theorem initial152_rank {X : Mat} {d : ℝ} (b : PairBound (hessian152 U X) d) :
    ‖truePair ν 1 ε (wick152 U X) 0/(Vol:ℂ)‖≤d/((n:ℝ)+1) := by
  have v := slab_volume_pos (n:=n) (M:=M)
  have ar : 0<area M := by
    have := NeZero.pos M
    unfold area
    positivity
  have card : (Fintype.card (BathPort M):ℝ)=2*area M := by simp [BathPort,area,pow_two]
  have j : ‖∑ o : BathPort M,faceSign o*hessian152 U X (portLeg n o) (portLeg n o)‖≤
      ∑ _o : BathPort M,d := by
    refine norm_sum_le_of_le _ fun o _ => ?_
    rw [norm_mul,show ‖faceSign o‖=1 by unfold faceSign; split <;> simp,one_mul]
    exact b.entry _ _
  rw [sum_const,nsmul_eq_mul,card_univ,card] at j
  rw [initial152_trace p a s,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos v,norm_mul,
    norm_div,norm_one,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ)≤1/2)) v.le).trans_eq ?_
  unfold slabVolume
  field_simp

end
end SlabHeat3D.EulerSum
