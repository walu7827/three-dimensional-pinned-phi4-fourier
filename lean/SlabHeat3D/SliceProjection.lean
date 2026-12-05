import SlabHeat3D.LowerAppellGradient
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth

private theorem complex_int {f : Ph → ℂ} (hf : TG f) (hp : 0<ν) (hq : 0≤g) (hr : 0≤ε) :
    Integrable f γ := by
  have a := (physical_temperate_integrable hp hq hr (Complex.reCLM.hasTemperateGrowth.comp hf)).1
  have b := (physical_temperate_integrable hp hq hr (Complex.imCLM.hasTemperateGrowth.comp hf)).1
  have c : Integrable (fun x => ((f x).re:ℂ)+((f x).im:ℂ)*Complex.I) γ :=
    a.ofReal.add (b.ofReal.mul_const _)
  simpa only [Complex.re_add_im] using c

include hν hg he in
theorem tempered_pair_integrable {p q : Ph → ℂ} (hp : TG p) (hq : TG q) :
    Integrable (fun x => conj (p x)*q x) γ :=
  complex_int ((Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp hp).mul hq)
    hν hg he

/-- In either slot a strictly lower polynomial sees only the
projection of the Appell tensor. -/
theorem appell_low_pair {K : (Fin (L+1) → J) → ℂ} {f p : Ph → ℂ}
    (hf : IsGibbsGrade U γ K f) (hp : p ∈ phasePolys n M L) :
    let a := energyAppellTensor U γ K
    let q := a-f
    q ∈ phasePolys n M L ∧
    Integrable (fun x => conj (p x)*q x) γ ∧
    (∫ x,conj (p x)*a x ∂γ)=(∫ x,conj (p x)*q x ∂γ) ∧
    (∫ x,conj (a x)*p x ∂γ)=(∫ x,conj (q x)*p x ∂γ) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  let a := energyAppellTensor U γ K
  have hq : a-f ∈ phasePolys n M L := by
    simpa only [sub_sub_sub_cancel_right] using
      (phasePolys n M L).sub_mem (appell_tensor_leading U γ K) hf.1
  have t := phase_polys_growth hp
  have hi := tempered_pair_integrable hν hg he t (energy_tensor_growth U γ K)
  obtain ⟨hj,hz⟩ := hf.2 hp
  have e : (∫ x,conj (p x)*a x ∂γ)=(∫ x,conj (p x)*(a-f) x ∂γ) := by
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub hi hj,hz,sub_zero]
  refine ⟨hq,tempered_pair_integrable hν hg he t (phase_polys_growth hq),e,?_⟩
  have c := congrArg (starRingEnd ℂ) e
  simpa only [←integral_conj,map_mul,starRingEnd_self_apply,mul_comm] using c

local notation "V" => slabVolume n M
local notation "X" => Fin (L+1+1) → J

/-- Project every undifferentiated tail in one degree range. Summing
the slice estimates restores the original tensor norm, even for
repeated coordinates. Together with appell_low_pair this supplies
the second small factor in both mixed gradient terms of R20. -/
theorem slice_projection_power {b : ℕ} {C : ℝ} (hb : L+1+1≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (K : X → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t) :
    let a := fun i => energyAppellTensor U γ (fun t => K (slotCons i t))
    ∃ f : J → Ph → ℂ,
      (∀ i,IsGibbsGrade U γ (fun t => K (slotCons i t)) (f i) ∧
        Integrable (fun x => ‖(a i-f i) x‖^2) γ) ∧
      (∑ i,testPower ν g ε (a i-f i)) ≤
        8*((L+1).factorial:ℝ)*
          (ε*Real.exp (chartExponent ν g (variationExponent ν g)*(((L+1:ℕ):ℝ)+1)^2))^2*
          ((∑ t,‖K t‖^2)/V) := by
  have le := (Nat.le_succ (L+1)).trans hb
  choose f hf using fun i => (exists_unique_gibbs_grade hν hg he hs le hc small
    (fun t => K (slotCons i t)) (complex_slice_symmetry hk i)).exists
  have p (i : J) := gibbs_grade_power hν hg he hs le hc small
    (fun t => K (slotCons i t)) (complex_slice_symmetry hk i) (hf i)
  refine ⟨f,fun i => ⟨hf i,(p i).1⟩,?_⟩
  refine (sum_le_sum (s:=univ) (fun i _ => (p i).2)).trans_eq ?_
  rw [←mul_sum,←sum_div,slot_sum_head (fun t => ‖K t‖^2)]

end
end SlabHeat3D
