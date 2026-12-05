import SlabHeat3D.MacroSumCost
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate

/-- R21 (184) on the original interacting board, with the input
conditions of R13 (111) and R11 (88) exposed. The phase is η/n.
The constants precede the dimensions and the number of layers.
The concrete physical families still need their time coefficients,
matrix bound, kernel support and uniform L¹ estimate. -/
theorem macro_density_sum {ν B A : ℝ} (hν : 0<ν) (hb : 0<B) (ha : 0≤A) :
    ∃ E c C : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M],0<n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (he : 0≤ε),ε≤E → ∀ hs : 3*ε<ν^4,
    ∀ (k : ℕ) (R : ℕ → ℝ) (w b : ℝ → ℂ),
      0<k → ε*Real.exp (C*(((2*k+4:ℕ):ℝ)+1)^4)≤1/10 →
      R 0=B*n → (∑ i ∈ (range k).erase 0,R i)≤n →
      (∀ i ∈ Set.Ico 1 k,1≤R i) → AntitoneOn R (Set.Ico 1 k) →
      MemLp w 2 (volume.restrict (Icc (0:ℝ) (B*n))) →
      Integrable b → (∀ r,B≤r → (∫ η : ℝ,portPhase η r*b η)=0) →
    ∀ (s : Set ℝ) (v : ℝ → ComplexSlots (SlabCoord (Site n M)) 2) (G : ℝ),
      MeasurableSet s → (∀ t ∈ s,0≤t) → (∀ i,IntegrableOn (fun t => v t i) s) →
      0≤G → (∀ η (x : SlabCoord (Site n M) → ℂ),
        cMass (fun y => ∑ i,x i*frequencyInput n M s v η ![i,y])≤G^2*cMass x) →
      let f := fun η => b η*appellStart hν (by norm_num : (0:ℝ)≤1) he (η/n) hs
        R w (frequencyInput n M s v η) (B*n)
      Integrable f ∧ ‖∫ η,f η‖≤(∫ η,‖b η‖)*(Real.sqrt (B*n/((n:ℝ)+1))*
        (macroSumCost c ε R (markIntegral (B*n) w) (timeSize (B*n) w) k*(Real.sqrt 2*G))) := by
  obtain ⟨E,c,ep,es,cp,control⟩ := uniform_layer_control hν
    (show 0≤B+1 by linarith) ha
  let C := max (fullGradeExponent ν 1) (2*gradeExponent ν 1)
  have pos : 0<C := by
    apply lt_of_lt_of_le _ (le_max_right _ _)
    unfold gradeExponent
    linarith [le_max_left (0:ℝ) (degreeExponent ν 1)]
  refine ⟨E,sourceRate c C,C,ep,es,by unfold sourceRate; positivity,pos,?_⟩
  intro n M inst hn aspect ε he small hs k R w b hk budget first total dur mono hw ib kernel
    s v G ms nonneg hv gp op
  have tp : 0<B*n := by positivity
  have a : SourceSchedule R w ((B+1)*n) k := by
    refine ⟨hk,first.symm ▸ tp,first.symm ▸ hw,dur,mono,?_⟩
    have h := sum_erase_add (range k) R (mem_range.mpr hk)
    rw [first] at h
    linarith
  have d : SourceDegreeBudget ν 1 ε C k := ⟨le_max_left _ _,le_max_right _ _,budget⟩
  obtain ⟨i,p⟩ := time_input_layer_bound hν (by norm_num : (0:ℝ)≤1) he hn hs tp.le
    (control n M aspect ε he small hs) a d ib kernel ms nonneg hv gp op
  rw [first] at p
  exact ⟨i,p.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (macro_sum_cost R cp.le pos.le he (mark_integral_nonneg _ _)
      (Real.sqrt_nonneg _) (by positivity) hk) (Real.sqrt_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _))⟩

end
end SlabHeat3D
