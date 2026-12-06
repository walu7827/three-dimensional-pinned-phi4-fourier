import SlabHeat3D.Double148Collect
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

local notation "Six" => Fin 6 → J

theorem contract148_cont (σ : Equiv.Perm (Fin 6)) (D : Mat) (V : Root) (A : Mat)
    (b c : J) : Continuous (fun t => contract148 σ D (labelledSixth V A t) b c) := by
  simp only [contract148_sum]
  have h := labelled148_cont V A
  fun_prop

theorem contract148_cut (σ : Equiv.Perm (Fin 6)) (D : Mat) (V : Root) (A : Mat)
    (L T ξ : ℝ) (b c : J) :
    contract148 σ D (raw148 V A L T ξ) b c=
      ∫ t in Icc L T,portPhase ξ t*contract148 σ D (labelledSixth V A t) b c := by
  let g := fun u : Six => if u (σ 0)=b ∧ u (σ 1)=c then
    D (u (σ 2)) (u (σ 3))*D (u (σ 4)) (u (σ 5)) else 0
  have e (X : ComplexSlots J 6) : contract148 σ D X b c=∑ u,g u*X u := by
    simp only [contract148,Matrix.of_apply,g,ite_mul,zero_mul]
  simp_rw [e]
  exact test148_raw V A L T ξ g

theorem sizeSum148 {I : Type*} (u : Finset I) (F : I → Mat) :
    size44 (∑ i ∈ u,F i)≤∑ i ∈ u,size44 (F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [size44,rowHS,cLength,cMass]
  | @insert i u e ih =>
    rw [sum_insert e,sum_insert e]
    exact (size152_add _ _).trans (add_le_add le_rfl ih)

/-- Time is integrated after taking the normalized Hilbert-Schmidt norm.
The phase has unit modulus on the entire interval. -/
theorem sizeIntegral148 {L T d : ℝ} (u : L≤T) (ξ : ℝ) (F : ℝ → Mat)
    (c : ∀ i j,Continuous (fun t => F t i j))
    (h : ∀ t ∈ Icc L T,size44 (F t)≤d) :
    size44 (fun i j => ∫ t in Icc L T,portPhase ξ t*F t i j)≤(T-L)*d := by
  have v : 0<Real.sqrt Vol := Real.sqrt_pos.mpr slab_volume_pos
  let f := fun t (x : J × J) => portPhase ξ t*F t x.1 x.2
  have k (x) : IntegrableOn (fun t => f t x) (Icc L T) :=
    ((phase_cont ξ).mul (c _ _)).integrableOn_Icc
  have w : ∀ᵐ t ∂volume.restrict (Icc L T),cLength (f t)≤Real.sqrt Vol*d := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold f
    rw [length_mul,port_phase_unit,one_mul]
    exact (inv_mul_le_iff₀ v).mp (h t ht)
  have z := length_integral_le (f:=f) k (integrable_const _) w
  rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr u),
    smul_eq_mul] at z
  apply (inv_mul_le_iff₀ v).mpr
  exact z.trans_eq (by ring)

end
end SlabHeat3D.EulerSum
