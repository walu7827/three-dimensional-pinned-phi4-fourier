import SlabHeat3D.FixedProduct
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
variable {ν ℓ T B : ℝ}

private theorem real_support {g : ℝ → ℝ} (s : tsupport g ⊆ Ioo 0 T) :
    tsupport (fun t => (g t : ℂ)) ⊆ Ioo 0 T := by
  apply Subset.trans _ s
  apply closure_mono
  intro t h z
  exact h (by simp [z])

private theorem test_integral_zero (y : ParityTimeSpace T) (h : y ∈ (fixedProducts T)ᗮ)
    (g : ℝ → ℝ) (c : ContDiff ℝ ∞ g) (k : HasCompactSupport g)
    (s : tsupport g ⊆ Ioo 0 T) : (∫ t, g t • y t ∂W(T))=0 := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous c.continuous
  have i : Integrable (fun t => g t • y t) W(T) :=
    ((Lp.memLp y).integrable (by norm_num)).bdd_smul C
      c.continuous.aestronglyMeasurable (ae_of_all _ b)
  apply polynomial_vector_total
  intro d
  let a : FixedProduct T := ⟨fun t => (g t:ℂ),Complex.ofRealCLM.contDiff.comp c,real_support s,d⟩
  have e : a.vector ∈ fixedProducts T := ⟨[a],by simp [fixedSum]⟩
  have z := (Submodule.mem_orthogonal _ _).mp h a.vector e
  rw [←integral_inner i]
  rw [L2.inner_def] at z
  refine Eq.trans (integral_congr_ae ?_) z
  filter_upwards [parity_product_ae T a.smooth.continuous (parity_polynomial_smooth d).1]
    with t ht
  have u : a.vector t=(g t:ℂ) • polynomialVector d := Subtype.ext ht
  rw [u,inner_smul_left,←Complex.coe_smul,inner_smul_right]
  simp

/-- Tensor density in the symmetry space of R13. Testing in time first
leaves a spatial vector, so the null set never depends on a spatial basis. -/
theorem fixed_products_dense (T : ℝ) : (fixedProducts T).topologicalClosure=⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply eq_bot_iff.mpr
  intro y hy
  have i : Integrable y W(T) := (Lp.memLp y).integrable (by norm_num)
  have z := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (U:=Ioo 0 T) (i.locallyIntegrable.locallyIntegrableOn _) (test_integral_zero y hy)
  have m : ∀ᵐ t ∂W(T), t ∈ Ioo 0 T := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  change y=0
  apply Lp.ext
  filter_upwards [z,m,Lp.coeFn_zero (E:=slabParity) (p:=2) (μ:=W(T))] with t a b d
  exact (a b).trans d.symm

private theorem seq_range {E : Type*} {D : Type*} [MetricSpace E] (f : D → E) (x : E)
    (h : x ∈ closure (range f)) : ∃ l : ℕ → D,Tendsto (fun j => f (l j)) atTop (𝓝 x) := by
  obtain ⟨v,e,c⟩ := mem_closure_iff_seq_limit.mp h
  choose l b using e
  exact ⟨l,c.congr (fun j => (b j).symm)⟩

theorem fixed_sum_approximation (φ : ParityTimeSpace T) :
    ∃ l : ℕ → List (FixedProduct T), Tendsto (fun j => fixedSum (l j)) atTop (𝓝 φ) := by
  apply seq_range (fixedSum (T:=T)) φ
  change φ ∈ (fixedProducts T).topologicalClosure
  rw [fixed_products_dense]
  exact Submodule.mem_top

end
end SlabHeat3D
