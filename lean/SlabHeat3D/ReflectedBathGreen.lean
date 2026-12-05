import SlabHeat3D.CellHitIntegral
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

/-- R1 before (11). Sum the disjoint leg regions of the actual backward
trace. The absolute integral estimate permits subsequent Duhamel integration. -/
theorem exit_green_integral (p : 0<ν) (hl : 0<ℓ) (T : ℝ) {f : PacketPoint → ℂ}
    (m : Measurable f) (i : Integrable f ρ) :
    Integrable (exitFlux ν ℓ f) (Measure.prod W(T) waveLaw) ∧
    (∫ q,‖exitFlux ν ℓ f q‖ ∂Measure.prod W(T) waveLaw)≤
      ℓ*((1/2)*(∫ x,‖f x‖ ∂ρ)) ∧
    (∫ q,exitFlux ν ℓ f q ∂Measure.prod W(T) waveLaw)=
      (ℓ:ℂ)*(∫ x,forwardHistory ν ℓ (T,x)*f x ∂ρ) := by
  have cover : (⋃ j,exitLeg ν ℓ j)=univ := by
    apply eq_univ_of_forall
    intro q
    exact mem_iUnion.mpr ⟨rayCount ν false (q.1/ℓ) (exitPoint q.2),rfl⟩
  have dis : Pairwise (Function.onFun Disjoint (exitLeg ν ℓ)) := by
    intro j k h
    exact disjoint_left.mpr fun _ a b => h (Eq.trans (Eq.symm a) b)
  have l := exit_leg_integrals p hl T (f:=f)
  obtain ⟨b,s,u⟩ := cell_hit_integrals p ℓ T m i
  have a (j) := (l j m i).2.2
  have v := integrableOn_iUnion_of_summable_integral_norm (fun j => (l j m i).1)
    (by simp_rw [a]; exact s.mul_left ℓ)
  rw [cover,integrableOn_univ] at v
  have c := integral_iUnion (exit_leg_meas ν ℓ) dis v.integrableOn
  have d := integral_iUnion (exit_leg_meas ν ℓ) dis v.norm.integrableOn
  rw [cover,setIntegral_univ] at c d
  refine ⟨v,?_,?_⟩
  · rw [d]
    simp_rw [a,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left u hl.le
  · rw [c]
    simp_rw [fun j => (l j m i).2.1,Complex.real_smul,tsum_mul_left,
      integral_tsum_of_summable_integral_norm b s]
    exact congrArg ((ℓ:ℂ)*·) (integral_congr_ae ((cell_hit_sum p ℓ T f).mono fun _ h => h.1))

/-- The signed bath functional applied to homogeneous transport. Use its
characteristic representative at the outgoing face, integrated in time. -/
def exitRead (ν ℓ : ℝ) (f : H) (r : ℝ) :=
  ∫ w,exitFactor ν w * rayValue ν false (r/ℓ) f (exitPoint w) ∂waveLaw

theorem reflected_green (p : 0<ν) (hl : 0<ℓ) (T : ℝ) (f : H) :
    Integrable (exitRead ν ℓ f) W(T) ∧
    (∫ r in Ioc 0 T,exitRead ν ℓ f r)=(ℓ:ℂ)*responsePair (forwardCumulative ν ℓ T) f := by
  obtain ⟨i,_,e⟩ := exit_green_integral p hl T (Lp.stronglyMeasurable f).measurable
    ((Lp.memLp f).integrable (by norm_num))
  refine ⟨i.integral_prod_left,(integral_prod _ i).symm.trans (e.trans ?_)⟩
  apply congrArg ((ℓ:ℂ)*·)
  apply integral_congr_ae
  filter_upwards [forward_cumulative_ae p ℓ T] with x h
  rw [h]

theorem reflected_green_step (p : 0<ν) (hl : 0<ℓ) (T : ℝ) (f : H) :
    (∫ r in Ioc 0 T,exitRead ν ℓ f r)=
      (ℓ:ℂ)*(∫ x,zeroCollisionStep ν ℓ (ℓ*x.1) T (reflectNormal x.2)*f x ∂ρ) := by
  rw [(reflected_green p hl T f).2,responsePair]
  apply congrArg ((ℓ:ℂ)*·)
  apply integral_congr_ae
  filter_upwards [forward_cumulative_reverse p hl T] with x h
  rw [h]

end
end SlabHeat3D
