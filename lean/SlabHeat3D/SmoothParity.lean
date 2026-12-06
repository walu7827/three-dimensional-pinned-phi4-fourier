import SlabHeat3D.ParitySymbols
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "K" => Lp ℂ 2 waveLaw
variable {ν ℓ : ℝ}

def slabChart (x : ℝ × RealTriple) : PacketPoint := (x.1,torusAngles x.2)

/-- Smoothness in the real angular lift, up to both walls. Boundedness
on the physical slab follows from compactness and continuity. -/
def SmoothSlabTest (g : C(PacketPoint,ℂ)) : Prop :=
  SlabTestParity g ∧ ContDiffOn ℝ ∞ (g ∘ slabChart) (Icc (0:ℝ) 1 ×ˢ univ)

private def chartFlip : Option Bool → (ℝ × RealTriple) → (ℝ × RealTriple)
  | none => fun x => (1-x.1,-x.2.1,x.2.2)
  | some true => fun x => (x.1,x.2.1,-x.2.2.1,x.2.2.2)
  | some false => fun x => (x.1,x.2.1,x.2.2.1,-x.2.2.2)

private theorem smooth_part (i : Option Bool) {g : C(PacketPoint,ℂ)}
    (h : ContDiff ℝ ∞ (g ∘ slabChart)) :
    ContDiff ℝ ∞ (axisSymbol i g ∘ slabChart) := by
  have t : ContDiff ℝ ∞ (chartFlip i) := by
    rcases i with _|(_|_) <;> simp only [chartFlip] <;> fun_prop
  have e (x) : axisPoint i (slabChart x)=slabChart (chartFlip i x) := by
    rcases i with _|(_|_) <;>
      simp [axisPoint,axisPosition,axisWave,reflectNormal,slabChart,torusAngles,chartFlip]
  simp only [Function.comp_def,axisSymbol,ContinuousMap.coe_mk,e]
  exact contDiff_const.mul (h.add (contDiff_const.mul (h.comp t)))

def parityPolynomial (T : ScalarPolynomialData) :=
  paritySymbol ⟨scalarPolynomial T.terms,scalar_polynomial_cont _⟩

theorem parity_polynomial_smooth (T : ScalarPolynomialData) : SmoothSlabTest (parityPolynomial T) := by
  refine ⟨parity_symbol_sign _,ContDiff.contDiffOn
    (smooth_part _ (smooth_part _ (smooth_part _ ?_)))⟩
  change ContDiff ℝ ∞ (fun x => scalarPolynomial T.terms (slabChart x))
  simp only [scalarPolynomial,scalarModeValue,slabChart,torusAngles,unitAngle,fourier_coe_apply,
    div_eq_mul_inv]
  have c : ContDiff ℝ ∞ (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

theorem slab_polynomial_approximation (f : H) (hf : f ∈ slabParity) :
    ∃ T : ℕ → ScalarPolynomialData,Tendsto
      (fun n => (response_test_mem (parityPolynomial (T n))).toLp _) atTop (𝓝 f) := by
  obtain ⟨T,t⟩ := polynomial_approximation (bareFrameClass f)
  let g := fun n => (⟨scalarPolynomial (T n).terms,scalar_polynomial_cont _⟩ : C(PacketPoint,ℂ))
  have e (n) : bareFrameClass ((response_test_mem (g n)).toLp _)=polynomialInput (T n) := by
    apply Lp.ext
    have a : ⇑(bareFrameClass ((response_test_mem (g n)).toLp _)) =ᵐ[frameLaw] g n ∘ framePoint :=
      (Lp.coeFn_compMeasurePreserving _ frame_point_law).trans
        (frame_point_law.quasiMeasurePreserving.ae (response_test_mem (g n)).coeFn_toLp)
    exact a.trans (symbol_class_ae (g n)).symm
  have u : Tendsto (fun n => (response_test_mem (g n)).toLp _) atTop (𝓝 f) := by
    apply bareFrameClass.isometry.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def,e] using t
  have v := (slabParity.starProjection.continuous.tendsto f).comp u
  rw [Submodule.starProjection_eq_self_iff.mpr hf] at v
  refine ⟨T,?_⟩
  change Tendsto (fun n => (response_test_mem (paritySymbol (g n))).toLp _) atTop (𝓝 f)
  simp only [parity_symbol_class]
  exact v

/-- Identification of R13's spatial test closure. -/
theorem smooth_slab_closure :
    closure {f : H | ∃ g : C(PacketPoint,ℂ),SmoothSlabTest g ∧
      (response_test_mem g).toLp _=f}=(slabParity : Set H) := by
  apply Subset.antisymm
  · apply closure_minimal _ slab_parity_closed
    rintro _ ⟨g,h,rfl⟩
    exact slab_test_mem h.1
  · intro f hf
    obtain ⟨T,t⟩ := slab_polynomial_approximation f hf
    exact mem_closure_of_tendsto t (Eventually.of_forall fun n =>
      ⟨parityPolynomial (T n),parity_polynomial_smooth _,rfl⟩)

end
end SlabHeat3D
