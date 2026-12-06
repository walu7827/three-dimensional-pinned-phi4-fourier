import SlabHeat3D.SymbolDensity
import SlabHeat3D.FrozenSlab
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M

/-- Finite translations with constant coefficients, hence usable at
every position and on every grid. -/
structure SpatialPolynomial where
  Index : Type
  finite : Fintype Index
  terms : Index → SlabMode
  fixed : ∀ a x,(terms a).coeff x=(terms a).coeff 0

attribute [instance] SpatialPolynomial.finite

def SpatialPolynomial.matrix (P : SpatialPolynomial) : Mat := slabQuantize P.terms

private def spatialTerm (i j : Bool) (t : ScalarMode) : SlabMode where
  output := i
  input := j
  normal := t.normal
  first := t.first
  second := t.second
  coeff := fun _ => t.weight*fourier t.position (unitAngle 0)
  continuous := continuous_const

private theorem spatial_scalar (f : PacketPoint → ℂ) (c : Continuous f)
    (h : ∀ x,f (0,x.2)=f x) {δ : ℝ} (d : 0<δ) :
    ∃ T : ScalarPolynomialData,∀ x : PacketPoint,
      ‖f x-scalarPolynomial T.terms (0,x.2)‖≤δ := by
  let g : C(SymbolTorus,ℂ) := ⟨fun x => f (0,x.2),c.comp (by fun_prop)⟩
  obtain ⟨a,ha⟩ := symbol_algebra_dense.exists_dist_lt g d
  obtain ⟨ι,fi,T,e⟩ := a.property
  letI := fi
  refine ⟨⟨ι,fi,T⟩,fun x => ?_⟩
  have m := (g-a.val).norm_coe_le_norm (symbolAngles (0,x.2))
  rw [dist_eq_norm] at ha
  change ‖f (0,x.2)-a.val (symbolAngles (0,x.2))‖≤_ at m
  rw [h x,e] at m
  exact m.trans ha.le

theorem spatial_density (f : PacketPoint → Bool → Bool → ℂ)
    (c : ∀ i j,Continuous (fun x => f x i j)) (h : ∀ x,f (0,x.2)=f x)
    {δ : ℝ} (d : 0<δ) :
    ∃ P : SpatialPolynomial,∀ x i j,‖f x i j-slabSymbol P.terms x i j‖≤δ := by
  choose T b using fun i j => spatial_scalar (fun x => f x i j) (c i j)
    (fun x => congrFun (congrFun (h x) i) j) d
  let ι := (ij : Bool × Bool) × (T ij.1 ij.2).Index
  let p := fun a : ι => spatialTerm a.1.1 a.1.2 ((T a.1.1 a.1.2).terms a.2)
  refine ⟨⟨ι,inferInstance,p,fun _ _ => rfl⟩,fun x i j => ?_⟩
  change ‖f x i j-slabSymbol p x i j‖≤δ
  have e : slabSymbol p x i j=scalarPolynomial (T i j).terms (0,x.2) := by
    unfold slabSymbol
    rw [Fintype.sum_sigma,Fintype.sum_prod_type]
    cases i <;> cases j <;>
      simp [p,modeSymbol,spatialTerm,scalarPolynomial,modeValue,
        scalarModeValue,modePhase]
  rw [e]
  exact b i j x

end
end SlabHeat3D
