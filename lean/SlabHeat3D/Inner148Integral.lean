import SlabHeat3D.Inner148Point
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
local notation "Four" => Fin 4 → J

local notation "Rows" => S → J → ℂ

def innerMatrix148 (V : Root) (D A : Mat) (L T ξ : ℝ) : Rows :=
  fun l b => ∫ t in Icc L T,portPhase ξ t*innerRows148 V D A t l b

theorem innerClass148_point (V : Root) (D A : Mat) (t : ℝ) (x : Four) :
    quarticClass148 D (labelledSixth V A t) 2 x=triple148 V (innerRows148 V D A t) x := by
  rw [quarticClass148,innerPairs148_sum,Finset.sum_apply]
  simp_rw [innerPoint148]
  simp only [triple148,innerRows148,Finset.sum_apply,mul_sum]
  rw [sum_comm (f:=fun l j => ∑ v,posQuartic148 V l (x 0)*posQuartic148 V l (x 1)*
    posQuartic148 V l (x 2)*innerStep148 V D A t v j l (x 3))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- R17 (148), third case. This is equality of the ordered coefficients
before applying either Wick evaluation. -/
theorem innerClass148 (V : Root) (D A : Mat) (L T ξ : ℝ) :
    quarticClass148 D (raw148 V A L T ξ) 2=triple148 V (innerMatrix148 V D A L T ξ) := by
  funext x
  have h (b : Kept148) : IntegrableOn (fun t => portPhase ξ t*
      singlePair148 D (labelledSixth V A t) b x) (Icc L T) :=
    ((phase_cont ξ).mul (singlePair148_cont V D A b x)).integrableOn_Icc
  have e : quarticClass148 D (raw148 V A L T ξ) 2 x=
      ∫ t in Icc L T,portPhase ξ t*quarticClass148 D (labelledSixth V A t) 2 x := by
    simp only [quarticClass148,Finset.sum_apply,singlePair148_cut,mul_sum]
    exact (integral_finset_sum _ fun b _ => h b).symm
  rw [e]
  simp_rw [innerClass148_point]
  let g := fun l => posQuartic148 V l (x 0)*posQuartic148 V l (x 1)*posQuartic148 V l (x 2)
  change (∫ t in Icc L T,portPhase ξ t*(∑ l,g l*innerRows148 V D A t l (x 3)))=_
  simp_rw [mul_sum]
  have m (l) : IntegrableOn (fun t => portPhase ξ t*(g l*innerRows148 V D A t l (x 3)))
      (Icc L T) := ((phase_cont ξ).mul (continuous_const.mul
        (innerRows148_cont V D A l (x 3)))).integrableOn_Icc
  rw [integral_finset_sum _ (fun l _ => m l)]
  refine sum_congr rfl fun l _ => ?_
  unfold innerMatrix148
  rw [←integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => mul_left_comm _ _ _

theorem innerFrame148_integral (V : Root) (D A : Mat) {L T d : ℝ} (u : L≤T)
    (h : ∀ t ∈ Icc L T,ReturnFrame (innerRows148 V D A t) d) (ξ : ℝ) :
    ReturnFrame (innerMatrix148 V D A L T ξ) ((T-L)*d) := by
  intro z
  let f := fun t l b => z b*(portPhase ξ t*innerRows148 V D A t l b)
  have i (l b) : IntegrableOn (fun t => f t l b) (Icc L T) :=
    (continuous_const.mul ((phase_cont ξ).mul (innerRows148_cont V D A l b))).integrableOn_Icc
  have e (l) : (∑ b,z b*innerMatrix148 V D A L T ξ l b)=
      ∫ t in Icc L T,∑ b,f t l b := by
    rw [integral_finset_sum _ (fun b _ => i l b)]
    simp only [f,innerMatrix148,integral_const_mul]
  simp_rw [e]
  have w : ∀ᵐ t ∂volume.restrict (Icc L T),cLength (fun l => ∑ b,f t l b)≤d*cLength z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp_rw [f,mul_left_comm (z _) (portPhase ξ t),←mul_sum]
    rw [length_mul,port_phase_unit,one_mul]
    exact h t ht z
  have q := length_integral_le (f:=fun t l => ∑ b,f t l b)
    (fun l => integrable_finset_sum _ fun b _ => i l b) (integrable_const _) w
  rw [setIntegral_const,Real.volume_real_Icc_of_le u,smul_eq_mul,←mul_assoc] at q
  exact q

end
end SlabHeat3D.EulerSum
