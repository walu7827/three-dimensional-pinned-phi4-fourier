import SlabHeat3D.OddPolynomial
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

abbrev SymbolTorus := WaveCircle × WaveCircle × WaveCircle × WaveCircle

def symbolAngles (x : PacketPoint) : SymbolTorus := (unitAngle x.1,x.2)

theorem symbol_angles_cont : Continuous symbolAngles := by unfold symbolAngles; fun_prop

private def productMode (a b : ScalarMode) : ScalarMode :=
  ⟨a.weight*b.weight,a.position+b.position,a.normal+b.normal,a.first+b.first,a.second+b.second⟩

private def conjugateMode (a : ScalarMode) : ScalarMode :=
  ⟨conj a.weight,-a.position,-a.normal,-a.first,-a.second⟩

private theorem constant_polynomial (c : ℂ) :
    ∃ (ι : Type) (_fi : Fintype ι) (T : ι → ScalarMode),∀ x : PacketPoint,c=@scalarPolynomial ι _fi T x := by
  refine ⟨Unit,inferInstance,fun _ => ⟨c,0,0,0,0⟩,?_⟩
  simp [scalarPolynomial,scalarModeValue]

/-- Use the actual four integer frequencies of the comparison matrices.
Position is put on a circle only for approximation in measure. -/
def symbolAlgebra : StarSubalgebra ℂ C(SymbolTorus,ℂ) where
  carrier := {f | ∃ (ι : Type) (_fi : Fintype ι) (T : ι → ScalarMode),
    ∀ x,f (symbolAngles x)=@scalarPolynomial ι _fi T x}
  zero_mem' := constant_polynomial 0
  one_mem' := constant_polynomial 1
  algebraMap_mem' := fun c => constant_polynomial c
  add_mem' := by
    rintro f h ⟨ι,fi,P,p⟩ ⟨κ,fk,Q,q⟩
    letI := fi
    letI := fk
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim P Q,fun x => ?_⟩
    rw [ContinuousMap.add_apply,p,q]
    simp [scalarPolynomial,Fintype.sum_sum_type]
  mul_mem' := by
    rintro f h ⟨ι,fi,P,p⟩ ⟨κ,fk,Q,q⟩
    letI := fi
    letI := fk
    refine ⟨ι × κ,inferInstance,fun t => productMode (P t.1) (Q t.2),fun x => ?_⟩
    rw [ContinuousMap.mul_apply,p,q]
    simp only [scalarPolynomial,Fintype.sum_prod_type,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [scalarModeValue,productMode,fourier_add]
    ring
  star_mem' := by
    rintro f ⟨ι,fi,P,p⟩
    letI := fi
    refine ⟨ι,fi,conjugateMode ∘ P,fun x => ?_⟩
    rw [ContinuousMap.star_apply,p,Complex.star_def]
    simp only [scalarPolynomial,scalarModeValue,Function.comp_apply,conjugateMode,
      fourier_neg,map_sum,map_mul]

private def torusMode (t : ScalarMode) : C(SymbolTorus,ℂ) :=
  ⟨fun x => t.weight*fourier t.position x.1*
    (fourier t.normal x.2.1*(fourier t.first x.2.2.1*fourier t.second x.2.2.2)),by fun_prop⟩

private theorem torus_mode_mem (t : ScalarMode) : torusMode t ∈ symbolAlgebra := by
  refine ⟨Unit,inferInstance,fun _ => t,fun x => ?_⟩
  rw [scalarPolynomial,Fintype.sum_unique]
  rfl

theorem symbol_algebra_separates : symbolAlgebra.SeparatesPoints := by
  intro x y h
  by_contra! e
  have p (t : ScalarMode) : torusMode t x=torusMode t y :=
    e _ ⟨torusMode t,torus_mode_mem t,rfl⟩
  have k {a b : WaveCircle} (u : fourier 1 a=fourier 1 b) : a=b := by
    rw [fourier_one,fourier_one,Subtype.coe_inj] at u
    exact AddCircle.injective_toCircle (by positivity) u
  apply h
  refine Prod.ext (k ?_) (Prod.ext (k ?_) (Prod.ext (k ?_) (k ?_)))
  · simpa [torusMode] using p ⟨1,1,0,0,0⟩
  · simpa [torusMode] using p ⟨1,0,1,0,0⟩
  · simpa [torusMode] using p ⟨1,0,0,1,0⟩
  · simpa [torusMode] using p ⟨1,0,0,0,1⟩

theorem symbol_algebra_dense : DenseRange (fun f : symbolAlgebra => (f : C(SymbolTorus,ℂ))) := by
  apply denseRange_subtype_val.mpr
  change Dense (symbolAlgebra : Set C(SymbolTorus,ℂ))
  rw [dense_iff_closure_eq,←StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      symbol_algebra_separates]
  rfl

end
end SlabHeat3D
