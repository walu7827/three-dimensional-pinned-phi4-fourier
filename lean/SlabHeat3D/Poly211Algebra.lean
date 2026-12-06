import SlabHeat3D.Polar206Grid
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate

/-- Real polynomials in the three commuting variables of R24 §1.
Keep the product order when evaluating the same expression on a board. -/
inductive RealPoly211 where
  | const (c : ℝ)
  | energy
  | first
  | second
  | add (P Q : RealPoly211)
  | mul (P Q : RealPoly211)

def RealPoly211.eval {A : Type*} [Add A] [Mul A] (c : ℝ → A) (x y z : A) :
    RealPoly211 → A
  | .const r => c r
  | .energy => x
  | .first => y
  | .second => z
  | .add P Q => P.eval c x y z + Q.eval c x y z
  | .mul P Q => P.eval c x y z * Q.eval c x y z

def RealPoly211.value (P : RealPoly211) (x : RealTriple) :=
  P.eval id x.1 x.2.1 x.2.2

private def algebra211 (K : Set RealTriple) : Subalgebra ℝ C(K,ℝ) where
  carrier := {f | ∃ P : RealPoly211,∀ x : K,f x=P.value x}
  zero_mem' := ⟨.const 0,fun _ => rfl⟩
  one_mem' := ⟨.const 1,fun _ => rfl⟩
  algebraMap_mem' := fun r => ⟨.const r,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨P,a⟩ ⟨Q,b⟩
    exact ⟨.add P Q,fun x => congrArg₂ (· + ·) (a x) (b x)⟩
  mul_mem' := by
    rintro f g ⟨P,a⟩ ⟨Q,b⟩
    exact ⟨.mul P Q,fun x => congrArg₂ (· * ·) (a x) (b x)⟩

private theorem separates211 (K : Set RealTriple) : (algebra211 K).SeparatesPoints := by
  intro x y h
  by_contra! t
  have a (f : C(K,ℝ)) (m : f ∈ algebra211 K) : f x=f y := t _ ⟨f,m,rfl⟩
  apply h
  apply Subtype.ext
  exact Prod.ext (a ⟨fun z => z.val.1,by fun_prop⟩ ⟨.energy,fun _ => rfl⟩)
    (Prod.ext (a ⟨fun z => z.val.2.1,by fun_prop⟩ ⟨.first,fun _ => rfl⟩)
      (a ⟨fun z => z.val.2.2,by fun_prop⟩ ⟨.second,fun _ => rfl⟩))

/-- Approximate on the actual compact image of the dispersion and
transverse cosines. The fiber condition allows independent reflections. -/
theorem approximate211 {X : SlabWave → RealTriple} (c : Continuous X)
    {f : SlabWave → ℝ} (d : Continuous f) (e : ∀ x y,X x=X y → f x=f y)
    {δ : ℝ} (h : 0<δ) :
    ∃ P : RealPoly211,∀ k,‖P.value (X k)-f k‖<δ := by
  let K := Set.range X
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_range c)
  let R := Set.rangeFactorization X
  have r : Function.Surjective R := Set.rangeFactorization_surjective
  have q := c.rangeFactorization.isClosedMap.isQuotientMap c.rangeFactorization r
  let g := fun z : K => f (r z).choose
  have t (x) : g (R x)=f x := e _ _ (congrArg Subtype.val (r (R x)).choose_spec)
  have u : Continuous g := q.continuous_iff.mpr (by rwa [show g ∘ R=f from funext t])
  obtain ⟨v,b⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (algebra211 K) (separates211 K) g u δ h
  obtain ⟨P,a⟩ := v.property
  exact ⟨P,fun k => by simpa only [a (R k),t] using b (R k)⟩

end
end SlabHeat3D.EulerSum
