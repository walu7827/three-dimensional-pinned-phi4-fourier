import SlabHeat3D.FaceResponseClock
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

theorem face_response_prefix {y v : ℝ → H} (o : y 0=0) (c : ContinuousOn y (Ici 0))
    (d : Continuous v) (g : ∀ b,0≤b → HasDerivWithinAt y (v b) (Ici 0) b)
    (f : H) {T t r : ℝ} (ht : t≤T) (hr : 0≤r) :
    (∫ b in Ioc 0 T,hitBy (b+r) t*responsePair f (v b))=
      if r≤t then responsePair f (y (t-r)) else 0 := by
  have e : (fun b => hitBy (b+r) t*responsePair f (v b))=
      (Iic (t-r)).indicator (fun b => responsePair f (v b)) := by
    funext b
    simp [hitBy,Set.indicator,le_sub_iff_add_le,ite_mul]
  have s : Ioc 0 T ∩ Iic (t-r)=Ioc 0 (t-r) := by
    ext b
    simp only [mem_inter_iff,mem_Ioc,mem_Iic]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.trans ((sub_le_self _ hr).trans ht)⟩,h.2⟩
  rw [e,setIntegral_indicator measurableSet_Iic,s]
  split
  next a =>
    have u := sub_nonneg.mpr a
    have l := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u
      (c.mono Icc_subset_Ici_self)
      (fun b hb => (g b hb.1.le).hasDerivAt (Ici_mem_nhds hb.1))
      (d.intervalIntegrable ..)
    rw [intervalIntegral.integral_of_le u,o,sub_zero] at l
    simp_rw [response_pair_dual]
    rw [ContinuousLinearMap.integral_comp_comm _ d.integrableOn_Ioc,l]
  next a => simp [Ioc_eq_empty (not_lt.mpr (sub_nonpos.mpr (le_of_not_ge a)))]

theorem face_tail_prefix (ℓpos : 0<ℓ) (z δ B : ℝ)
    {y v : ℝ → H} (o : y 0=0) (c : ContinuousOn y (Ici 0)) (d : Continuous v)
    (g : ∀ b,0≤b → HasDerivWithinAt y (v b) (Ici 0) b)
    (f : H) {r : ℝ} (hr : 0≤r) :
    (∫ b in Ioc 0 (ℓ*B),faceTail ℓ z δ B (b+r)*responsePair f (v b))=
      ∫ h in Ioc δ B,tentSlope ℓ z h*
        (if r≤ℓ*h then responsePair f (y (ℓ*h-r)) else 0) := by
  have t : Continuous (fun b => responsePair f (v b)) :=
    response_pair_cont.comp (continuous_const.prodMk d)
  rw [face_tail_swap ℓ z δ B r _ t.integrableOn_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  rw [face_response_prefix o c d g f (mul_le_mul_of_nonneg_left hh.2 ℓpos.le) hr]

end
end SlabHeat3D
