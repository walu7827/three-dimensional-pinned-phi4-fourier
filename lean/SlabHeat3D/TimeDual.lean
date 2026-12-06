import SlabHeat3D.WindowShift
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

theorem time_pair_flip (f g : ParityTimeSpace T) : parityTimePair f g=parityTimePair g f := by
  unfold parityTimePair responsePair
  simp only [mul_comm]

theorem time_pair_integrable (f g : ParityTimeSpace T) :
    Integrable (fun t => responsePair (f t) (g t)) W(T) := by
  have v (x : ParityTimeSpace T) := slabParity.subtypeL.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable x)
  have a := response_pair_cont.comp_aestronglyMeasurable ((v f).prodMk (v g))
  exact ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).mono' a
    (ae_of_all _ fun t => response_pair_bound (f t) (g t))

theorem parity_pair_bound (f g : ParityTimeSpace T) : ‖parityTimePair f g‖≤‖f‖*‖g‖ := by
  have c := integral_mul_norm_le_Lp_mul_Lq (μ:=W(T)) Real.HolderConjugate.two_two
    (f:=⇑f) (g:=⇑g) (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow,←window_square,Real.sqrt_sq (norm_nonneg _)] at c
  exact (norm_integral_le_of_norm_le ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm)
    (ae_of_all _ fun t => response_pair_bound (f t) (g t))).trans c

/-- Linear in the second slot for the bilinear convention of R13. -/
def timeDual (f : ParityTimeSpace T) : ParityTimeSpace T →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := parityTimePair f
      map_add' := fun g h => by
        unfold parityTimePair
        rw [←integral_add (time_pair_integrable f g) (time_pair_integrable f h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g h] with t e
        rw [e,Pi.add_apply,Submodule.coe_add]
        simp only [response_pair_dual,map_add]
      map_smul' := fun z g => by
        unfold parityTimePair
        refine Eq.trans ?_ (integral_smul (μ:=W(T)) z (fun t => responsePair (f t) (g t)))
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul z g] with t e
        change (z • g) t=z • g t at e
        refine (congrArg (fun x : slabParity => responsePair (f t) x) e).trans ?_
        change responsePair (f t) (z • (g t : H))=z • responsePair (f t) (g t)
        simp only [response_pair_dual,map_smul] }
    ‖f‖ (parity_pair_bound f)

theorem time_dual_apply (f g : ParityTimeSpace T) : timeDual f g=parityTimePair f g := rfl

end
end SlabHeat3D
