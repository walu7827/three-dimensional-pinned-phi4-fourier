import SlabHeat3D.MixedLagProjection
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
variable {R : ℝ}

open Matrix
local notation "Row" => S → J → ℝ
local notation "XYZ" => J × J × J

def mixedFeature (B : Root) (a b : Row) (i : S) (x : XYZ) (s : ℝ) :=
  oneCoefficientFlow B s (a i) x.1*oneCoefficientFlow B s (a i) x.2.1*
    oneCoefficientFlow B s (b i) x.2.2

def mixedStationary (B : Root) (a b : Row) (i j : S) (z : ℝ × ℝ) :=
  mixedLag B z.1 z.2 (a i) (a j)^2*mixedLag B z.1 z.2 (b i) (b j)

def mixedProjected (B : Root) (a b : Row) (i j : S) (z : ℝ × ℝ) :=
  (oneCoefficientFlow B z.1 (a i) ⬝ᵥ oneCoefficientFlow B z.2 (a j))^2*
    (oneCoefficientFlow B z.1 (b i) ⬝ᵥ oneCoefficientFlow B z.2 (b j))

theorem mixed_feature_cont (B : Root) (a b : Row) (i : S) (x : XYZ) :
    Continuous (mixedFeature B a b i x) := by
  have u := mixed_flow_cont B (a i)
  have v := mixed_flow_cont B (b i)
  unfold mixedFeature
  fun_prop

theorem mixed_stationary_cont (B : Root) (a b : Row) (i j : S) :
    Continuous (mixedStationary B a b i j) :=
  ((mixed_cont B (a i) (a j)).pow 2).mul (mixed_cont B (b i) (b j))

theorem mixed_projected_cont (B : Root) (a b : Row) (i j : S) :
    Continuous (mixedProjected B a b i j) := by
  have u := mixed_flow_cont B (a i)
  have v := mixed_flow_cont B (a j)
  have w := mixed_flow_cont B (b i)
  have y := mixed_flow_cont B (b j)
  unfold mixedProjected dotProduct
  fun_prop

theorem mixed_feature_dot (B : Root) (a b : Row) (i j : S) (z : ℝ × ℝ) :
    mixedProjected B a b i j z=∑ x,mixedFeature B a b i x z.1*mixedFeature B a b j x z.2 := by
  rw [mixedProjected,sq,mul_assoc]
  unfold dotProduct
  rw [sum_mul_sum,sum_mul_sum]
  simp only [mixedFeature,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

variable {α : Type*} [Fintype α]

/-- Tensor the three designated lines in order before projecting.
The third line may use a different site and component. -/
theorem mixed_product_psd {A B C D : Matrix α α ℝ} (b : B.PosSemidef) (d : D.PosSemidef)
    (ab : (A-B).PosSemidef) (cd : (C-D).PosSemidef) :
    (of (fun i j => A i j^2*C i j-B i j^2*D i j)).PosSemidef := by
  have a : A.PosSemidef := by simpa using ab.add b
  have h := (entry_product_psd (entry_product_psd a a) cd).add
    (entry_product_psd (entry_product_psd ab (a.add b)) d)
  convert h using 1
  ext
  simp only [of_apply,sub_apply,add_apply]
  ring

theorem mixed_projection (a b : Row) (t : α → ℝ) (i : α → S)
    (ht : ∀ v,0≤t v) (x : α → ℝ) :
    0≤∑ v,∑ w,x v*(mixedStationary U a b (i v) (i w) (t v,t w)-
      mixedProjected U a b (i v) (i w) (t v,t w))*x w := by
  have h := mixed_product_psd
    (row_gram_psd (fun v => oneCoefficientFlow U (t v) (a (i v))))
    (row_gram_psd (fun v => oneCoefficientFlow U (t v) (b (i v))))
    (mixed_remainder hν he hs t (a ∘ i) ht) (mixed_remainder hν he hs t (b ∘ i) ht)
  simpa only [star_trivial,dotProduct,mulVec,mul_sum,of_apply,mixedMatrix,mixedStationary,
    mixedProjected,Function.comp_apply,mul_assoc] using (posSemidef_iff_dotProduct_mulVec.mp h).2 x

end
end SlabHeat3D.EulerSum
