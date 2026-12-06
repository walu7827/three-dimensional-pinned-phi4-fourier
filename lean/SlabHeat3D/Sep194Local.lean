import SlabHeat3D.Sep194Pick
namespace SlabHeat3D.EulerSum
open Finset Matrix MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)

local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Gₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℝ

variable {A H : ∀ n : ℕ, 3*ε n<ν^4 →
  Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ}

/-- Uniform finite-distance approximation in the slab operator norm.
The distance is fixed before taking the size limit. -/
def Local194 (A : ∀ n : ℕ,3*ε n<ν^4 → Gₙ n) : Prop :=
  (∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ s,‖A n s‖≤C) ∧
  ∀ t : ℝ,0<t → ∃ r : ℕ,∀ᶠ n in atTop,∀ s,∃ P : Gₙ n,
    near192 site192 site192 r P ∧ ‖A n s-P‖≤t

theorem product194 (ha : Local194 A) (hb : Local194 H) :
    Local194 (fun n s => A n s*H n s) := by
  obtain ⟨⟨C,cp,h⟩,f⟩ := ha
  obtain ⟨⟨D,dp,q⟩,g⟩ := hb
  constructor
  · refine ⟨C*D,mul_nonneg cp dp,?_⟩
    filter_upwards [h,q] with n u v
    exact fun s => (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (u s) (v s) (norm_nonneg _) cp)
  intro t ht
  obtain ⟨b,bp,acc⟩ := product_accuracy192 cp dp ht
  obtain ⟨r,w⟩ := f b bp
  obtain ⟨d,z⟩ := g b bp
  refine ⟨r+d,?_⟩
  filter_upwards [h,q,w,z] with n u v i j
  intro s
  obtain ⟨P,l,x⟩ := i s
  obtain ⟨Q,k,y⟩ := j s
  exact ⟨P*Q,near_product192 l k,acc _ _ _ _ (u s) (v s) x y⟩

theorem chart194 : Local194 (fun n s => shortChart (W n s)) := by
  refine ⟨⟨forwardCost ν 1,zero_le_one.trans (forward_cost_one zero_le_one),
    Eventually.of_forall fun n s => chart_norm192 p (a n) s⟩,?_⟩
  intro t ht
  obtain ⟨P,_,h⟩ := roots192 p ht
  refine ⟨P.natDegree,Eventually.of_forall fun n s => ?_⟩
  obtain ⟨l,_,e,_⟩ := h n (m n) (a n) s
  exact ⟨_,chart_near192 l,chart_error192 ht.le e⟩

theorem inverse194 : Local194 (fun n s => shortChart (W n s)⁻¹) := by
  refine ⟨⟨1+1/ν,by positivity,
    Eventually.of_forall fun n s => chart_inverse_norm192 p (a n) s⟩,?_⟩
  intro t ht
  obtain ⟨_,Q,h⟩ := roots192 p ht
  refine ⟨Q.natDegree,Eventually.of_forall fun n s => ?_⟩
  obtain ⟨_,l,_,e⟩ := h n (m n) (a n) s
  exact ⟨_,chart_near192 l,chart_error192 ht.le e⟩

theorem drift194 : Local194 (fun n s => (energyDriftMatrix (W n s))ᵀ) := by
  have dp := zero_le_one.trans (drift_cost_one (ν:=ν) zero_le_one)
  refine ⟨⟨driftCost ν 1,dp,Eventually.of_forall fun n s => ?_⟩,?_⟩
  · rw [transpose_norm192]
    exact op192 dp (energy_drift_bound p zero_le_one (a n) s)
  intro t ht
  obtain ⟨r,h⟩ := generator192 p 1 ht
  refine ⟨r,Eventually.of_forall fun n s => ?_⟩
  simpa only [one_smul] using h n (m n) (a n) s

end
end SlabHeat3D.EulerSum
