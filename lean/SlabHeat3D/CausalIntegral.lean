import SlabHeat3D.FrameImageEnergy
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Integrate a pointwise estimate over the causal triangle. The kernel
is continuous on the square before restriction to s ≤ t. -/
theorem causal_integral_bound {T : ℝ} {x a b : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (cx : Continuous x) (ca : Continuous a) (cb : Continuous b)
    (ck : Continuous (Function.uncurry k))
    (left : ∀ t ∈ Set.Icc 0 T,x t≤a t+∫ s in Set.Icc 0 t,k t s)
    (right : ∀ s ∈ Set.Icc 0 T,(∫ t in Set.Icc s T,k t s)≤b s) :
    (∫ t in Set.Icc 0 T,x t)≤(∫ t in Set.Icc 0 T,a t)+∫ s in Set.Icc 0 T,b s := by
  let L := (volume : Measure ℝ).restrict (Set.Icc 0 T)
  letI : IsFiniteMeasure L := by unfold L; infer_instance
  let z := fun t s => if s≤t then k t s else 0
  have i : Integrable (Function.uncurry k) (L.prod L) := by
    unfold L
    rw [Measure.prod_restrict]
    exact ck.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have iz : Integrable (Function.uncurry z) (L.prod L) :=
    i.indicator (measurableSet_le measurable_snd measurable_fst)
  have m : ∀ᵐ t ∂L,t ∈ Set.Icc 0 T := ae_restrict_mem measurableSet_Icc
  have u : (∫ t,x t ∂L)≤∫ t,a t+(∫ s,z t s ∂L) ∂L := by
    apply integral_mono_ae cx.integrableOn_Icc (ca.integrableOn_Icc.integrable.add iz.integral_prod_left)
    filter_upwards [m] with t ht
    change x t≤a t+∫ s,(Set.Iic t).indicator (k t) s ∂L
    have e : Set.Iic t ∩ Set.Icc 0 T=Set.Icc 0 t :=
      Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
    rw [integral_indicator measurableSet_Iic,show L=volume.restrict (Set.Icc 0 T) from rfl,
      Measure.restrict_restrict measurableSet_Iic,e]
    exact left t ht
  have ia : Integrable a L := ca.integrableOn_Icc
  have il : Integrable (fun t => ∫ s,z t s ∂L) L := iz.integral_prod_left
  rw [integral_add ia il,
    integral_integral_swap (f:=z) iz] at u
  refine u.trans (add_le_add le_rfl (integral_mono_ae iz.integral_prod_right cb.integrableOn_Icc ?_))
  filter_upwards [m] with s hs
  change (∫ t,(Set.Ici s).indicator (fun t => k t s) t ∂L)≤b s
  have e : Set.Ici s ∩ Set.Icc 0 T=Set.Icc s T :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
  rw [integral_indicator measurableSet_Ici,show L=volume.restrict (Set.Icc 0 T) from rfl,
    Measure.restrict_restrict measurableSet_Ici,e]
  exact right s hs

theorem time_pair_bound {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (p : ∀ t,0≤f t) (q : ∀ t,0≤g t) (a b : ℝ) :
    (∫ t in Set.Icc a b,f t*g t)≤Real.sqrt (∫ t in Set.Icc a b,f t^2)*
      Real.sqrt (∫ t in Set.Icc a b,g t^2) := by
  let L := (volume : Measure ℝ).restrict (Set.Icc a b)
  have u : MemLp f 2 L := (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr
    (cf.pow 2).integrableOn_Icc
  have v : MemLp g 2 L := (memLp_two_iff_integrable_sq cg.aestronglyMeasurable).mpr
    (cg.pow 2).integrableOn_Icc
  have e := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=L) Real.HolderConjugate.two_two
    (f:=f) (g:=g) (Eventually.of_forall p) (Eventually.of_forall q)
    (by simpa using u) (by simpa using v)
  simpa only [Real.sqrt_eq_rpow,Real.rpow_two] using e

theorem time_mass_mono {f : ℝ → ℝ} (cf : Continuous f) (hf : ∀ t,0≤f t)
    {a b c d : ℝ} (ha : a≤b) (hd : c≤d) :
    (∫ t in Set.Icc b c,f t)≤∫ t in Set.Icc a d,f t :=
  setIntegral_mono_set cf.integrableOn_Icc (Eventually.of_forall hf)
    (Eventually.of_forall (fun _ h => ⟨ha.trans h.1,h.2.trans hd⟩))

end
end SlabHeat3D
