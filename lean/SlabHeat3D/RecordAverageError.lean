import SlabHeat3D.FrequencyError
import SlabHeat3D.RecordWeight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

theorem record_average_error {δ n b z T A D H : ℝ} (hd : 0<δ) (hn : 0<n)
    (hb : δ*n≤b) (hz : 0<z) (hT : 1≤T) (p : 0≤H)
    {f g : ℝ → ℝ → ℂ} (mf : Measurable (Function.uncurry f)) (mg : Measurable (Function.uncurry g))
    (a : ∀ t ∈ Set.Icc (δ*n) b,∀ l,‖f t l‖≤A)
    (d : ∀ t ∈ Set.Icc (δ*n) b,∀ l,‖f t l-g t l‖≤D+H*phasePenalty t T l) :
    RecordIntegrable z (δ*n) b f ∧ RecordIntegrable z (δ*n) b g ∧
    ‖recordAverage z (δ*n) b f-recordAverage z (δ*n) b g‖≤
      D+H*((20/δ+40)*(T/n*Real.log (2+n))) := by
  let R := D+H*((20/δ+40)*(T/n*Real.log (2+n)))
  have k (t) (ht : t ∈ Set.Icc (δ*n) b) :=
    frequency_error hd hn ht.1 hT p
      (show Measurable (f t) from mf.comp (measurable_const.prodMk measurable_id))
      (show Measurable (g t) from mg.comp (measurable_const.prodMk measurable_id)) (a t ht) (d t ht)
  have m := frequency_mean_measurable mf
  have v := frequency_mean_measurable mg
  have s : 0≤δ*n := (mul_pos hd hn).le
  have t₀ : δ*n ∈ Set.Icc (δ*n) b := ⟨le_rfl,hb⟩
  have ap : 0≤A := (norm_nonneg _).trans (a _ t₀ 0)
  have rp : 0≤R := (norm_nonneg _).trans (k _ t₀).2.2.2
  have i := (record_weight_control hz s hb ap m (fun t ht => (k t ht).2.2.1)).1
  have j := (record_weight_control hz s hb (add_nonneg ap rp) v (fun t ht => by
    have e := k t ht
    have w := norm_add_le (frequencyMean f t) (frequencyMean g t-frequencyMean f t)
    rw [show frequencyMean f t+(frequencyMean g t-frequencyMean f t)=frequencyMean g t by abel, norm_sub_rev] at w
    exact w.trans (add_le_add e.2.2.1 e.2.2.2))).1
  refine ⟨⟨fun t ht => (k t ht).1,i⟩,⟨fun t ht => (k t ht).2.1,j⟩,?_⟩
  rw [recordAverage,recordAverage,←intervalIntegral.integral_sub i j]
  simp_rw [←mul_sub]
  exact (record_weight_control hz s hb rp (f:=fun t => frequencyMean f t-frequencyMean g t)
    (m.sub v) (fun t ht => (k t ht).2.2.2)).2

end
end SlabHeat3D
