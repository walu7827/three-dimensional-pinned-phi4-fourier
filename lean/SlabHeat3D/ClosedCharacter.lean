import SlabHeat3D.ClosedWaves
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

def closedProduct (a b c d : Fn) (X : ℝ) (k : FreeWaves) :=
  a (X,k.1)*b (X,k.2.1)*c (X,k.2.2)*d (X,lastWave k)

theorem closed_product_cont {a b c d : Fn} (p : Continuous a) (q : Continuous b)
    (r : Continuous c) (s : Continuous d) (X : ℝ) : Continuous (closedProduct a b c d X) := by
  unfold closedProduct
  fun_prop

private theorem character_last (h : RelativeStep) (k : FreeWaves) :
    stepWave h (lastWave k)=conj (stepWave h k.1)*conj (stepWave h k.2.1)*conj (stepWave h k.2.2) := by
  have a (n : ℤ) (x y : WaveCircle) :
      fourier n (x+y)=fourier n x*fourier n y := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  simp only [stepWave,lastWave,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
  simp [a]
  ring

theorem closed_character_integral (a b c : Fn) (t : RowTerm) (X : ℝ) :
    (∫ k,closedProduct a b c (rowSymbol t) X k ∂freeLaw)=
    localCoefficient a X t.step*localCoefficient b X t.step*localCoefficient c X t.step*rowValue t X := by
  let f := fun (g : Fn) (x : SlabWave) => g (X,x)*conj (stepWave t.step x)
  have e (k : FreeWaves) : closedProduct a b c (rowSymbol t) X k=
      f a k.1*(f b k.2.1*f c k.2.2)*rowValue t X := by
    simp only [closedProduct,rowSymbol,character_last,f]
    ring
  simp_rw [e]
  rw [integral_mul_const,freeLaw,integral_prod_mul (f a)
    (fun x : SlabWave × SlabWave => f b x.1*f c x.2),integral_prod_mul,←mul_assoc (∫ x,f a x ∂waveLaw) (∫ x,f b x ∂waveLaw) (∫ x,f c x ∂waveLaw)]
  rfl

end
end SlabHeat3D
