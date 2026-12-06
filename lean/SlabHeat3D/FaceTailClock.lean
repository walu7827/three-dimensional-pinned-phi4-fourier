import SlabHeat3D.FaceTentWeight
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

/-- The same indicator decomposition is used first at a single impact
and then against the fixed-board derivative. -/
theorem face_tail_swap (ℓ z δ B b T : ℝ) {g : ℝ → ℂ} (i : IntegrableOn g (Ioc 0 T)) :
    (∫ r in Ioc 0 T,faceTail ℓ z δ B (r+b)*g r)=
      ∫ h in Ioc δ B,tentSlope ℓ z h*(∫ r in Ioc 0 T,hitBy (r+b) (ℓ*h)*g r) := by
  let F := fun r h => hitBy (r+b) (ℓ*h)*(g r*tentSlope ℓ z h)
  have m : Measurable (fun q : ℝ × ℝ => hitBy (q.1+b) (ℓ*q.2)) :=
    hit_by_measurable.comp ((measurable_fst.add measurable_const).prodMk
      (measurable_const.mul measurable_snd))
  have j : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc δ B))) :=
    (Integrable.mul_prod i ((tent_slope_cont ℓ z).integrableOn_Ioc)).bdd_mul
      m.aestronglyMeasurable (ae_of_all _ fun _ => hit_by_bound ..)
  refine Eq.trans ?_ ((integral_integral_swap (f:=F) j).trans ?_)
  · apply integral_congr_ae
    filter_upwards with r
    rw [faceTail,←integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun h => by dsimp only [F]; ring)
  · apply integral_congr_ae
    filter_upwards with h
    rw [←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun r => by dsimp only [F]; ring)

private theorem overlap {T d b t : ℝ} (hd : 0≤d) (hb : 0≤b) (ht : t≤T) :
    (∫ r in Ioc 0 T,hitBy (r+b) t*hitBy d r)=((max (t-b-d) 0:ℝ):ℂ) := by
  have e : (fun r => hitBy (r+b) t*hitBy d r)=
      (Icc d (t-b)).indicator (fun _ => (1:ℂ)) := by
    funext r
    simp only [Set.indicator,mem_Icc,hitBy,le_sub_iff_add_le]
    split_ifs <;> simp_all
  have a : Icc d (t-b) ⊆ Icc 0 T :=
    fun _ h => ⟨hd.trans h.1,h.2.trans ((sub_le_self _ hb).trans ht)⟩
  rw [←integral_Icc_eq_integral_Ioc,e,setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr a,setIntegral_const,Real.volume_real_Icc,Complex.real_smul,mul_one]

theorem face_tail_clock (hl : 0<ℓ) (n : ℕ) (z : ℝ) (hB : δ≤B)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (∫ r in Ioc 0 (ℓ*B),faceTail ℓ (z*n) δ B (r+b)*hitBy (ℓ*a) r)=
      faceRecordClock n z δ B (b/ℓ+a) := by
  have i : IntegrableOn (hitBy (ℓ*a)) (Ioc 0 (ℓ*B)) :=
    (integrable_const (1:ℝ)).mono'
      (hit_by_measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun _ => hit_by_bound ..)
  rw [face_tail_swap _ _ _ _ _ _ i,faceRecordClock,intervalIntegral.integral_of_le hB]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  rw [overlap (mul_nonneg hl.le ha) hb (mul_le_mul_of_nonneg_left hh.2 hl.le),
    tentSlope,←Complex.ofReal_mul]
  congr 1
  have e : max (ℓ*h-b-ℓ*a) 0=ℓ*max 0 (h-(b/ℓ+a)) := by
    rw [mul_max_of_nonneg _ _ hl.le,mul_zero,max_comm]
    congr 1
    field_simp
    ring
  rw [e]
  field_simp

end
end SlabHeat3D
