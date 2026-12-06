import SlabHeat3D.BareSymbolApprox
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "Poly₀" => SpatialPolynomial → SpatialPolynomial → SpatialPolynomial → PacketPoint → ℂ

theorem bare_wave_cont {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    [LocallyCompactSpace Y] {f : Y → SlabWave → ℂ} (c : Continuous (Function.uncurry f)) :
    Continuous (fun y => ∫ k,f y k ∂waveLaw) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ:=waveLaw) c isCompact_univ

theorem bare_wave_integrable {f : SlabWave → ℂ} (c : Continuous f) : Integrable f waveLaw :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bare_matched_cont {a c : Field₀} (h : Continuous (Function.uncurry a))
    (g : Continuous (Function.uncurry c)) :
    Continuous (Function.uncurry (fun t => matchedSymbol (a t) (c t))) := by
  apply bare_wave_cont (f:=fun z : ℝ × PacketPoint => fun k =>
    a z.1 (z.2.1,k)*c z.1 (z.2.1,z.2.2-k))
  exact (h.comp (continuous_fst.fst.prodMk
    (continuous_fst.snd.fst.prodMk continuous_snd))).mul
    (g.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
      (continuous_fst.snd.snd.sub continuous_snd))))

theorem bare_approx_matched {ν L : ℝ} {a c : Field₀} {b d : Poly₀}
    (h : BareApprox ν L a b) (g : BareApprox ν L c d) :
    BareApprox ν L (fun t => matchedSymbol (a t) (c t))
      (fun D X Z => matchedSymbol (b D X Z) (d D X Z)) := by
  refine ⟨bare_matched_cont h.exactCont g.exactCont,?_,?_⟩
  · intro D X Z
    apply bare_wave_cont (f:=fun x : PacketPoint => fun k =>
      b D X Z (x.1,k)*d D X Z (x.1,x.2-k))
    exact ((h.polyCont D X Z).comp (continuous_fst.fst.prodMk continuous_snd)).mul
      ((g.polyCont D X Z).comp (continuous_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd)))
  · intro r p
    filter_upwards [bare_pair_error h g r p] with δ u
    intro t ht D X Z q x hx
    have i (f l : PacketPoint → ℂ) (cf : Continuous f) (cl : Continuous l) :
        Integrable (fun k => f (x.1,k)*l (x.1,x.2-k)) waveLaw :=
      bare_wave_integrable (by fun_prop)
    have ca : Continuous (a t) := h.exactCont.comp (continuous_const.prodMk continuous_id)
    have cc : Continuous (c t) := g.exactCont.comp (continuous_const.prodMk continuous_id)
    rw [matchedSymbol,matchedSymbol,←integral_sub (i _ _ ca cc)
      (i _ _ (h.polyCont D X Z) (g.polyCont D X Z))]
    simpa using norm_integral_le_of_norm_le_const (μ:=waveLaw)
      (Eventually.of_forall fun k => u t ht D X Z q (x.1,k) (x.1,x.2-k) hx hx)

def BareMatrixApprox (ν L : ℝ) (a : ℝ → Sym)
    (b : SpatialPolynomial → SpatialPolynomial → SpatialPolynomial → Sym) :=
  ∀ i j,BareApprox ν L (fun t x => a t x i j) (fun D X Z x => b D X Z x i j)

theorem bare_matrix_mul {ν L : ℝ} {a c : ℝ → Sym}
    {b d : SpatialPolynomial → SpatialPolynomial → SpatialPolynomial → Sym}
    (h : BareMatrixApprox ν L a b) (g : BareMatrixApprox ν L c d) :
    BareMatrixApprox ν L (fun t x => a t x*c t x) (fun D X Z x => b D X Z x*d D X Z x) := by
  intro i j
  simp only [Matrix.mul_apply,Fintype.sum_bool]
  exact bare_approx_sum (bare_approx_mul (h i true) (g true j))
    (bare_approx_mul (h i false) (g false j))

end
end SlabHeat3D
