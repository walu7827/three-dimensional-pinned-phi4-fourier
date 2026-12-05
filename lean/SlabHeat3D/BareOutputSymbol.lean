import SlabHeat3D.BareProductApprox
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

theorem bare_line_joint {ν : ℝ} (hν : 0<ν) (i j : Bool) :
    Continuous (fun z : ℝ × PacketPoint => lineSymbol ν z.1 z.2 i j) := by
  have w : Continuous (fun z : ℝ × PacketPoint => bareFrequency ν z.2) :=
    (dispersion_cont ν).comp continuous_snd
  have a (b : Bool) : Continuous (fun z : ℝ × PacketPoint => inverseScale (bareFrequency ν z.2) b) := by
    unfold inverseScale
    split
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp w).inv₀ (fun z => by
        change (bareFrequency ν z.2:ℂ) ≠ 0
        exact_mod_cast (bare_frequency_pos hν z.2).ne')
  unfold lineSymbol polarSymbol lineRate
  dsimp only
  apply Continuous.mul _ (a j)
  apply (a i).mul
  apply continuous_finset_sum
  intro s _
  fun_prop

theorem bare_chart_approx (ν L : ℝ) :
    BareMatrixApprox ν L (fun _ x => bareSymbol ν x) (fun D _ _ => spatialSymbol D) := by
  intro i j
  refine ⟨(bare_symbol_cont ν i j).comp continuous_snd,
    fun D _ _ => slab_symbol_continuous D.terms i j,?_⟩
  intro r p
  filter_upwards [(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with δ h
  exact fun _ _ _ _ _ q x _ => (q.chart x i j).trans h.le

theorem bare_line_approx {ν : ℝ} (hν : 0<ν) (L : ℝ) :
    BareMatrixApprox ν L (fun t x => lineSymbol ν t x) (fun _ X _ => spatialSymbol X) := by
  intro i j
  refine ⟨bare_line_joint hν i j,fun _ X _ => slab_symbol_continuous X.terms i j,?_⟩
  intro r p
  filter_upwards [(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with δ h
  exact fun _ _ _ _ _ q x _ => (q.line x i j).trans h.le

theorem bare_zero_approx {ν : ℝ} (hν : 0<ν) (L : ℝ) :
    BareMatrixApprox ν L (fun _ x => lineSymbol ν 0 x) (fun _ _ Z => spatialSymbol Z) := by
  intro i j
  refine ⟨(line_symbol_cont hν 0 i j).comp continuous_snd,
    fun _ _ Z => slab_symbol_continuous Z.terms i j,?_⟩
  intro r p
  filter_upwards [(eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with δ h
  exact fun _ _ _ _ _ q x _ => (q.zero x i j).trans h.le

/-- The frozen quadratic Hessian before polarization in R9 (77).
Both two-time factors are now the exact undamped bare multipliers. -/
def bareOutputSymbol (ν : ℝ) (f : Sym) (t : ℝ) :=
  let d : Sym := fun x => bareSymbol ν x
  let c : ℝ → Sym := fun u x => lineSymbol ν u x
  let p := fun x => c t x*d x
  let r := fun x => c 0 x*d x
  let y := fun x => f x*(d x*p x)
  shiftProducts (fun x => p x false) (fun x => r x false) (fun x => y x true)

theorem bare_selected_approx {ν L : ℝ} {p r y : ℝ → Sym}
    {P R Y : SpatialPolynomial → SpatialPolynomial → SpatialPolynomial → Sym}
    (a : BareMatrixApprox ν L p P) (b : BareMatrixApprox ν L r R)
    (c : BareMatrixApprox ν L y Y) :
    BareMatrixApprox ν L
      (fun t => shiftProducts (fun x => p t x false) (fun x => r t x false) (fun x => y t x true))
      (fun D X Z => shiftProducts (fun x => P D X Z x false) (fun x => R D X Z x false)
        (fun x => Y D X Z x true)) :=
  bare_approx_products
    (p:=fun t x => p t x false) (r:=fun t x => r t x false) (y:=fun t x => y t x true)
    (P:=fun D X Z x => P D X Z x false) (R:=fun D X Z x => R D X Z x false)
    (Y:=fun D X Z x => Y D X Z x true) (a false) (b false) (c true)

theorem bare_output_approx {ν : ℝ} (hν : 0<ν) (L : ℝ) {f : Sym}
    (hf : ∀ i j,Continuous (fun x => f x i j)) :
    BareMatrixApprox ν L (bareOutputSymbol ν f) (fun D X Z => shiftOutputSymbol D X Z f) := by
  have a : BareMatrixApprox ν L (fun _ => f) (fun _ _ _ => f) :=
    fun i j => bare_approx_fixed _ (hf i j)
  have d := bare_chart_approx ν L
  have p := bare_matrix_mul (bare_line_approx hν L) d
  have r := bare_matrix_mul (bare_zero_approx hν L) d
  exact bare_selected_approx p r (bare_matrix_mul a (bare_matrix_mul d p))

end
end SlabHeat3D
