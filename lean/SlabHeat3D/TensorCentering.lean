import SlabHeat3D.PhysicalWickBlocks
import SlabHeat3D.GibbsPolynomialGrade
import SlabHeat3D.EnergyAppellGradient
namespace SlabHeat3D
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sesquilinear centered pairing, with conjugation on the first test
as in the harmonic grade pairing. -/
def centeredPair (μ : Measure Ω) (f g : Ω → ℂ) :=
  (∫ x,conj (f x)*g x ∂μ)-conj (∫ x,f x ∂μ)*(∫ x,g x ∂μ)

private theorem weighted_integral {X : Type*} [Fintype X] (μ : Measure Ω)
    (f : X → Ω → ℝ) (c : X → ℂ) (h : ∀ i,Integrable (f i) μ) :
    Integrable (fun x => ∑ i,(f i x:ℂ)*c i) μ ∧
    (∫ x,∑ i,(f i x:ℂ)*c i ∂μ)=∑ i,(((∫ x,f i x ∂μ):ℝ):ℂ)*c i := by
  have u (i : X) : Integrable (fun x => (f i x:ℂ)*c i) μ :=
    (h i).ofReal.mul_const _
  refine ⟨integrable_finset_sum _ (fun i _ => u i),?_⟩
  rw [integral_finset_sum _ (fun i _ => u i)]
  simp only [integral_mul_const,integral_complex_ofReal]

theorem centered_pair_sum {X Y : Type*} [Fintype X] [Fintype Y] (μ : Measure Ω)
    (f : X → Ω → ℝ) (g : Y → Ω → ℝ) (c : X → ℂ) (d : Y → ℂ)
    (hf : ∀ i,Integrable (f i) μ) (hg : ∀ j,Integrable (g j) μ)
    (hp : ∀ i j,Integrable (fun x => f i x*g j x) μ) :
    let u := fun x => ∑ i,(f i x:ℂ)*c i
    let v := fun x => ∑ j,(g j x:ℂ)*d j
    Integrable u μ ∧ Integrable v μ ∧ Integrable (fun x => conj (u x)*v x) μ ∧
    centeredPair μ u v=∑ i,∑ j,
      (((∫ x,f i x*g j x ∂μ)-(∫ x,f i x ∂μ)*(∫ x,g j x ∂μ):ℝ):ℂ)*(conj (c i)*d j) := by
  intro u v
  obtain ⟨iu,eu⟩ := weighted_integral μ f c hf
  obtain ⟨iv,ev⟩ := weighted_integral μ g d hg
  have e : (fun x => conj (u x)*v x)=
      fun x => ∑ i,∑ j,((f i x*g j x:ℝ):ℂ)*(conj (c i)*d j) := by
    funext x
    simp only [u,v,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,Complex.ofReal_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have h (i) := weighted_integral μ (fun j x => f i x*g j x) (fun j => conj (c i)*d j) (hp i)
  refine ⟨iu,iv,by rw [e]; exact integrable_finset_sum _ (fun i _ => (h i).1),?_⟩
  rw [centeredPair,e,integral_finset_sum _ (fun i _ => (h i).1)]
  unfold u v
  rw [eu,ev,map_sum,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [(h i).2,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

variable {n M k l : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- The independent tensor indices become the two slots in the
labelled generating function. Coincident coordinates keep separate labels. -/
theorem tensor_wick_entry (B : Matrix (Site n M) (Site n M) ℝ)
    (μ H : Measure (Phase n M)) [IsProbabilityMeasure H]
    (a : Fin k → J) (d : Fin l → J) :
    (∫ x,energyAppell B H a x*energyAppell B H d x ∂μ)-
      (∫ x,energyAppell B H a x ∂μ)*(∫ x,energyAppell B H d x ∂μ)=
    wickCovariance μ H (fun i x => energyChart B x (Sum.elim a d i))
      (leftLabels (Fin k) (Fin l)) univ := by
  let u : Fin k ↪ Fin k ⊕ Fin l := ⟨Sum.inl,Sum.inl_injective⟩
  let v : Fin l ↪ Fin k ⊕ Fin l := ⟨Sum.inr,Sum.inr_injective⟩
  have left : univ ∩ leftLabels (Fin k) (Fin l)=univ.map u := by rw [univ_inter]; rfl
  have right : univ\leftLabels (Fin k) (Fin l)=univ.map v := by
    ext i
    cases i <;> simp [leftLabels,v]
  rw [wickCovariance,left,right]
  simp_rw [appell_map]
  rfl

end
end SlabHeat3D
