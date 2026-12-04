import SlabHeat3D

/-! Checks written against the observable and normalization of the paper.
The volume, cut, nonlinearity and time are quantified after the storage
constant. This file exports no additional physical theorem. -/
open SlabHeat3D MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false

example {n M : ℕ} [NeZero M] (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g)
    (hε : 0≤ε) (T : ℝ≥0) (hT : 0<T) :
    let μ := preparedLaw n M ν g ε
    let Q := fun d (z : PreparedSample n M) => recordQ ν g ε T (microPath ν g ε d z)
    let J := deriv (fun d => ∫ z,Q d z ∂μ) 0/((M:ℝ)^2*(T:ℝ))
    J=(∫ z,(Q 0 z)^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ)) ∧ J ∈ Icc (0:ℝ) (1/2) :=
  physical_net_heat_response (M:=M) hν hg hε hn hT

example {n M : ℕ} [NeZero M] (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g)
    (hε : 0≤ε) (T : ℝ≥0) :
    HasDerivAt (fun d => ∫ z,recordQ ν g ε T (microPath ν g ε d z) ∂preparedLaw n M ν g ε)
      ((M:ℝ)^2*(T:ℝ)/2-∫ t in (0:ℝ)..T,((T:ℝ)-t)*
        (∫ z,equilibriumSourceAt ν g ε 0 z * equilibriumSourceAt ν g ε t z ∂preparedLaw n M ν g ε)) 0 :=
  physical_heat_correlation_derivative (M:=M) hν hg hε hn T

example (ν g : ℝ) (hν : 0<ν) (hg : 0≤g) :
    ∃ C : ℝ, 0≤C ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ), 0≤ε → ε≤1 →
      ∀ (j : Fin n) (T : ℝ≥0), 0<T →
        let μ := preparedLaw n M ν g ε
        let ξ := fun z : PreparedSample n M => microPath ν g ε 0 z
        let Y := fun z => ∫ t in (0:ℝ)..T,sectionCurrent g (ξ z t).1 (ξ z t).2 j
        let Q := fun z => recordQ ν g ε T (ξ z)
        Var[planeStorage (M:=M) ν g ε j;gibbs n M ν g ε]≤((n:ℝ)+1)*(M:ℝ)^2*C ∧
          |Real.sqrt ((∫ z,Y z^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ)))-
            Real.sqrt ((∫ z,Q z^2 ∂μ)/(2*(M:ℝ)^2*(T:ℝ)))|≤Real.sqrt (2*C*((n:ℝ)+1)/(T:ℝ)) := by
  refine ⟨storageVarianceConstant ν g,storageVarianceConstant_nonneg ν g,?_⟩
  intro n M _ ε hε hε1 j T hT
  dsimp only
  refine ⟨?_,physical_uniform_plane_fluctuation (M:=M) hν hg hε hε1 j hT⟩
  have h := physical_plane_storage_variance (M:=M) hν hg hε hε1 j
  have card : (Fintype.card (Site n M):ℝ)=((n:ℝ)+1)*(M:ℝ)^2 := by simp [Site,Fintype.card_prod,pow_two]
  rwa [card] at h
end
