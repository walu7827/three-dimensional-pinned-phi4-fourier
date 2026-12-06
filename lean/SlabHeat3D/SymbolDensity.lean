import Mathlib.MeasureTheory.Measure.Regular
import SlabHeat3D.SymbolSpace
import SlabHeat3D.FrameTorus
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

/-- The index set is allowed to change with the approximation. -/
structure ScalarPolynomialData where
  Index : Type
  finite : Fintype Index
  terms : Index → ScalarMode

attribute [instance] ScalarPolynomialData.finite

def polynomialInput (T : ScalarPolynomialData) := polynomialClass T.terms

theorem polynomial_input_dense : DenseRange polynomialInput := by
  let pull := Lp.compMeasurePreservingₗᵢ ℂ frameAngles frame_angles_preserving (E:=ℂ) (p:=2)
  let embed := ContinuousMap.toLp 2 angleLaw ℂ (E:=ℂ)
  haveI : angleLaw.WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure angleLaw
  have d : DenseRange embed := ContinuousMap.toLp_denseRange ℂ angleLaw ℂ (by norm_num)
  have h := frame_pullback_surjective.denseRange.comp
    (d.comp symbol_algebra_dense embed.continuous) pull.continuous
  intro f
  refine closure_mono ?_ (h f)
  rintro _ ⟨u,rfl⟩
  obtain ⟨ι,fi,T,t⟩ := u.property
  letI := fi
  refine ⟨⟨ι,fi,T⟩,Lp.ext ?_⟩
  let a : C(PacketPoint,ℂ) := ⟨scalarPolynomial T,scalar_polynomial_cont T⟩
  refine (symbol_class_ae a).trans (EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving (embed u.val) frame_angles_preserving).symm)
  filter_upwards [frame_angles_preserving.quasiMeasurePreserving.ae
    (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) angleLaw u.val)] with q e
  exact (t (framePoint q)).symm.trans e.symm

theorem symbol_class_dense : DenseRange symbolClass := by
  intro f
  refine closure_mono ?_ (polynomial_input_dense f)
  rintro _ ⟨u,rfl⟩
  exact ⟨⟨scalarPolynomial u.terms,scalar_polynomial_cont _⟩,rfl⟩

theorem polynomial_approximation (a : SymbolSpace) :
    ∃ T : ℕ → ScalarPolynomialData,Tendsto (fun j => polynomialInput (T j)) atTop (𝓝 a) := by
  obtain ⟨v,e,h⟩ := mem_closure_iff_seq_limit.mp (polynomial_input_dense a)
  choose T p using e
  exact ⟨T,by simpa only [p] using h⟩

end
end SlabHeat3D
