import SlabHeat3D.Bulk205Kernel
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "X" => ComplexSlots J (k+1)

/-- Only the periodic comparison is cut at fixed time. The original
local matrix still has upper endpoint (B+1)n. -/
def periodicCut205 (ν R : ℝ) : G :=
  (6:ℝ) • periodicKernel205 ν 0 false-
    (6:ℝ) • (∫ t in Icc (0:ℝ) R,periodicReturn205 ν t)

theorem tail_limit205 {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0)) :
    Tendsto (fun R => ∫ t in Ioi R,f t) atTop (𝓝 0) := by
  have q := tendsto_setIntegral_of_antitone (s:=Ioi) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi h) ⟨0,i⟩
  have e : (⋂ t : ℝ,Ioi t)=∅ := by
    ext x
    simp only [mem_iInter,Set.mem_Ioi,Set.notMem_empty,iff_false]
    exact fun h => (lt_irrefl x) (h x)
  simpa only [e,setIntegral_empty] using q

theorem open_tail205 {R T : ℝ} (hr : 0≤R)
    {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0)) (q : ∀ t,0<t → 0≤f t)
    (d : ∀ t ∈ Icc (0:ℝ) T,‖kernel197 U t true‖≤f t) :
    ‖∫ t in Ioc R T,returnMatrix203 U t‖≤∫ t in Ioi R,f t := by
  have j := i.mono_set (Ioi_subset_Ioi hr)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (return_cont203 U).integrableOn_Ioc.norm (j.mono_set Ioc_subset_Ioi_self) ?_).trans
    (setIntegral_mono_set j ?_ (Eventually.of_forall fun _ h => h.1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    have tp := hr.trans_lt h.1
    exact (l2_opNorm_mul _ _).trans ((mul_le_mul (d t ⟨tp.le,h.2⟩)
      ((transpose_norm192 _).le.trans (prop_norm202 p a s tp.le))
      (norm_nonneg (propMatrix192 U t)ᵀ) (q t tp)).trans_eq (mul_one _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    exact q t (hr.trans_lt h)

theorem integrated205 {B R : ℝ} (hr : 0≤R) (ht : R≤(B+1)*n)
    {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0)) (q : ∀ t,0<t → 0≤f t)
    (d : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),‖kernel197 U t true‖≤f t)
    (h : Fin (k+1)) (x : X) {b e : ℝ} (hb : layerSize x≤b)
    (z : layerSize (leg194 (kernel197 U 0 false-periodicKernel205 ν 0 false) h x)≤e)
    (w : ∀ t ∈ Icc (0:ℝ) R,
      layerSize (leg194 (returnMatrix203 U t-periodicReturn205 ν t) h x)≤e) :
    layerSize (leg194 (localMatrix203 U B-periodicCut205 ν R) h x)≤
      6*(e+(e*R+(∫ t in Ioi R,f t)*b)) := by
  let L := pack204.comp (mark204 h x).toContinuousLinearMap
  have normL (A : G) : ‖L A‖=layerSize (leg194 A h x) := pack_norm204 _
  let T := (B+1)*n
  let F := fun t => returnMatrix203 U t-periodicReturn205 ν t
  have c : Continuous F := (return_cont203 U).sub (periodic_cont205 p)
  have j : ‖L (∫ t in Icc (0:ℝ) R,F t)‖≤e*R := by
    rw [←L.integral_comp_comm (c.integrableOn_Icc)]
    have v := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (0:ℝ) R)
      (measure_Icc_lt_top) (fun t ht => (normL (F t)).le.trans (w t ht))
    simpa only [Real.volume_real_Icc,sub_zero,max_eq_left hr] using v
  have y : ‖L (∫ t in Ioc R T,returnMatrix203 U t)‖≤(∫ t in Ioi R,f t)*b := by
    rw [normL]
    exact (leg_size202 _ h x).trans (mul_le_mul (open_tail205 p a s hr i q d)
      hb (layer_size_nonneg _) ((norm_nonneg (∫ t in Ioc R T,returnMatrix203 U t)).trans (open_tail205 p a s hr i q d)))
  have eq : localMatrix203 U B-periodicCut205 ν R=(6:ℝ) •
      ((kernel197 U 0 false-periodicKernel205 ν 0 false)-
        ((∫ t in Icc (0:ℝ) R,F t)+(∫ t in Ioc R T,returnMatrix203 U t))) := by
    have v := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      ((return_cont203 U).intervalIntegrable 0 R) ((return_cont203 U).intervalIntegrable R T)
    rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le (hr.trans ht)] at v
    unfold localMatrix203 periodicCut205 F
    rw [integral_sub (return_cont203 U).integrableOn_Icc (periodic_cont205 p).integrableOn_Icc,
      integral_Icc_eq_integral_Ioc,←v,integral_Icc_eq_integral_Ioc]
    simp only [integral_Icc_eq_integral_Ioc,smul_sub,smul_add]
    abel
  rw [←normL,eq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<6),
    map_sub,map_add]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_
    ((norm_add_le _ _).trans (add_le_add j y)))) (by norm_num)
  rwa [normL]

end
end SlabHeat3D.EulerSum
