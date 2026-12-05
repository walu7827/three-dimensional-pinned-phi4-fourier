import SlabHeat3D.BareFourthForce
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ

local notation "Z" => EuclideanSpace ℝ J
local notation "γ" => energyNormal J

theorem normal_pair_integrable (A C : Sq) :
    Integrable (fun z : Z => wickTwo A (fun i => z i)*wickTwo C (fun i => z i)) γ := by
  have h (i j) := (normal_wick_entry C i j).1.const_mul (A i j)
  have u := (integrable_finset_sum univ (fun i _ =>
    integrable_finset_sum univ (fun j _ => h i j))).const_mul (1/2:ℂ)
  simpa only [normal_wick_expand A,mul_assoc,sum_mul] using u

theorem bare_wick_conjugate (A : Sq) (z : J → ℝ) :
    conj (wickTwo (fun i j => conj (A i j)) z)=wickTwo A z := by
  simp only [wickTwo,map_mul,map_div₀,map_one,map_ofNat,map_sum,map_sub,starRingEnd_self_apply,
    Complex.conj_ofReal,apply_ite (starRingEnd ℂ),map_zero]

/-- Orthogonality in the auxiliary chart tests a conjugated residual.
Use the conjugate test there and undo both conjugations. The resulting
standard Gaussian identity is bilinear, as required in (77). -/
theorem normal_projection_pair {ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
    (A C : Sq) (F : (J → ℝ) → ℂ) (c : Continuous F)
    (h : let V := hartreeEnergyRoot n M hν zero_le_one he hs
         IsHarmonicTwo V (fun x => F (energyChart V x)) (fourthWick V C)) :
    Integrable (fun z : Z => wickTwo A (fun i => z i)*F (fun i => z i)) γ ∧
    (∫ z : Z,wickTwo A (fun i => z i)*F (fun i => z i) ∂γ)=
      ∫ z : Z,wickTwo A (fun i => z i)*wickTwo C (fun i => z i) ∂γ := by
  let D := fun i j => conj (A i j)
  let g := fun z : Z => conj (F (fun i => z i)-wickTwo C (fun i => z i))*wickTwo D (fun i => z i)
  have cg : Continuous g := by
    unfold g wickTwo
    fun_prop
  have w := chart_normal_map (n:=n) (M:=M) hν zero_le_one he hs
  have v := h.2 (halfSlots D)
  unfold fourthWick at v
  rw [harmonic_two_tensor hν zero_le_one he hs,harmonic_two_tensor hν zero_le_one he hs] at v
  have a : Integrable g γ := (w.integrable_comp cg.aestronglyMeasurable).mp v.1
  have b : (∫ z,g z ∂γ)=0 := by
    rw [←w.map_eq,integral_map w.measurable.aemeasurable cg.aestronglyMeasurable]
    exact v.2
  let u := fun z : Z => wickTwo A (fun i => z i)*wickTwo C (fun i => z i)
  have d := normal_pair_integrable A C
  have e : (fun z : Z => wickTwo A (fun i => z i)*F (fun i => z i))=
      fun z => conj (g z)+u z := by
    funext z
    unfold g u D
    rw [map_mul,starRingEnd_self_apply,bare_wick_conjugate]
    ring
  have k : Integrable (fun z => conj (g z)) γ := by
    have m : Continuous (fun z => conj (g z)) := by fun_prop
    exact a.norm.mono' m.aestronglyMeasurable (ae_of_all _ fun z => by simp)
  rw [e]
  exact ⟨k.add d,by rw [integral_add k d,integral_conj,b,map_zero,zero_add]⟩

end
end SlabHeat3D
