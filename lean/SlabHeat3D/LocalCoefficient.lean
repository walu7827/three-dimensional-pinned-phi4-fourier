import SlabHeat3D.RowTranslation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

def waveLaw : Measure SlabWave := waveHaar.prod (waveHaar.prod waveHaar)

instance waveLaw_probability : IsProbabilityMeasure waveLaw := by unfold waveLaw; infer_instance

/-- Relative displacement coefficient with normalized angular Haar law. -/
def localCoefficient (f : PacketPoint → ℂ) (X : ℝ) (h : RelativeStep) :=
  ∫ k,f (X,k)*conj (stepWave h k) ∂waveLaw

private theorem circle_match (p q : ℤ) :
    (∫ k,fourier p k*conj (fourier q k) ∂waveHaar)=if p=q then 1 else 0 := by
  have e := orthonormal_iff_ite.mp (orthonormal_fourier (T:=2*π)) q p
  rw [ContinuousMap.inner_toLp AddCircle.haarAddCircle (fourier _) (fourier _)] at e
  simpa [waveHaar,eq_comm] using e

theorem step_match (a b : RelativeStep) :
    (∫ k,stepWave a k*conj (stepWave b k) ∂waveLaw)=if a=b then 1 else 0 := by
  let f := fun p q : ℤ => fun k : WaveCircle => fourier p k*conj (fourier q k)
  have e (k : SlabWave) : stepWave a k*conj (stepWave b k)=
      f a.1 b.1 k.1*(f a.2.1 b.2.1 k.2.1*f a.2.2 b.2.2 k.2.2) := by
    simp only [stepWave,f,map_mul]
    ring
  simp_rw [e]
  rw [waveLaw,integral_prod_mul (f a.1 b.1) (fun k : WaveCircle × WaveCircle =>
    f a.2.1 b.2.1 k.1*f a.2.2 b.2.2 k.2),integral_prod_mul]
  unfold f
  rw [circle_match,circle_match,circle_match]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

theorem local_finite_sum {ι : Type} [Fintype ι] (T : ι → RowTerm)
    (X : ℝ) (h : RelativeStep) :
    localCoefficient (fun x => ∑ i,rowSymbol (T i) x) X h=
    ∑ i,if (T i).step=h then rowValue (T i) X else 0 := by
  have a (i) : Integrable (fun k => rowSymbol (T i) (X,k)*conj (stepWave h k)) waveLaw := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold rowSymbol rowValue stepWave
    fun_prop
  simp only [localCoefficient,sum_mul]
  rw [integral_finset_sum _ (fun i _ => a i)]
  refine sum_congr rfl fun i _ => ?_
  simp only [rowSymbol,mul_assoc]
  rw [integral_const_mul,step_match]
  split <;> simp

end
end SlabHeat3D
