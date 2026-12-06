import SlabHeat3D.Return44FixedWindow
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
variable {R : ℝ}

def mixedWeight (z : ℝ × ℝ) := (1+|z.1-z.2|)^(-((14:ℝ)/13))

theorem mixed_weight_cont : Continuous mixedWeight :=
  (continuous_const.add (continuous_fst.sub continuous_snd).abs).rpow continuous_const
    (fun z => Or.inl (show (1:ℝ)+|z.1-z.2|≠0 by positivity))

theorem mixed_weight_row {R s : ℝ} (hs : s ∈ Icc (0:ℝ) R) :
    (∫ t in Icc (0:ℝ) R,mixedWeight (s,t))≤26 := by
  let f := fun x : ℝ => (1+x)^(-((14:ℝ)/13))
  have cost (L : ℝ) (h : 0≤L) : (∫ t in (0:ℝ)..L,f t)≤13 := by
    rw [intervalIntegral.integral_of_le h,←integral_Icc_eq_integral_Ioc]
    exact mark_decay_integral h
  have c : Continuous (fun t => mixedWeight (s,t)) :=
    mixed_weight_cont.comp (continuous_const.prodMk continuous_id)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hs.1.trans hs.2),
    ←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 s)
      (c.intervalIntegrable s R)]
  have l : (∫ t in (0:ℝ)..s,mixedWeight (s,t))=∫ t in (0:ℝ)..s,f t := by
    rw [intervalIntegral.integral_congr (g:=fun t => f (s-t)) ?_,
      intervalIntegral.integral_comp_sub_left f,sub_self,sub_zero]
    rw [uIcc_of_le hs.1]
    intro t ht; simp [mixedWeight,f,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have r : (∫ t in s..R,mixedWeight (s,t))=∫ t in (0:ℝ)..R-s,f t := by
    rw [intervalIntegral.integral_congr (g:=fun t => f (t-s)) ?_,
      intervalIntegral.integral_comp_sub_right f,sub_self]
    rw [uIcc_of_le hs.2]
    intro t ht; simp [mixedWeight,f,abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  rw [l,r]
  linarith only [cost s hs.1,cost (R-s) (sub_nonneg.mpr hs.2)]local notation "λ₀" => volume.restrict (Icc (0:ℝ) R)

theorem mixed_schur {E : ℝ → ℝ} (he : Integrable E λ₀) (hp : ∀ t,0≤E t)
    {K : ℝ × ℝ → ℝ} (hk : Integrable K ((λ₀).prod λ₀)) {C : ℝ} (hc : 0≤C)
    (bound : ∀ s ∈ Icc (0:ℝ) R,∀ t ∈ Icc (0:ℝ) R,
      2*K (s,t)≤C*mixedWeight (s,t)*(E s+E t)) :
    (∫ z,K z ∂(λ₀).prod λ₀)≤26*C*(∫ s,E s ∂λ₀) := by
  let f := fun z : ℝ × ℝ => E z.1*mixedWeight z
  have hf : Integrable f ((λ₀).prod λ₀) := by
    have h := he.mul_prod (integrable_const (μ:=λ₀) (1:ℝ))
    simp only [mul_one] at h
    rw [Measure.prod_restrict] at h ⊢
    exact IntegrableOn.mul_continuousOn h mixed_weight_cont.continuousOn
      (isCompact_Icc.prod isCompact_Icc)
  have one : (∫ z,f z ∂(λ₀).prod λ₀)≤26*(∫ s,E s ∂λ₀) := by
    rw [integral_prod _ hf,←integral_const_mul]
    apply integral_mono_ae hf.integral_prod_left (he.const_mul 26)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=R))] with s hs
    simp only [f]; rw [integral_const_mul,mul_comm 26]
    exact mul_le_mul_of_nonneg_left (mixed_weight_row hs) (hp s)
  have two : (∫ z,2*K z ∂(λ₀).prod λ₀)≤∫ z,C*(f z+f z.swap) ∂(λ₀).prod λ₀ := by
    apply integral_mono_ae (hk.const_mul 2) ((hf.add hf.swap).const_mul C)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (μ:=volume.prod volume)
      ((measurableSet_Icc (a:=(0:ℝ)) (b:=R)).prod measurableSet_Icc)] with z hz
    obtain ⟨s,t⟩ := z
    apply (bound s hz.1 t hz.2).trans_eq
    simp only [Pi.add_apply,Function.comp_apply,f,mixedWeight,Prod.swap_prod_mk,abs_sub_comm t s]
    ring
  have hs : Integrable (fun z => f (Prod.swap z)) ((λ₀).prod λ₀) := hf.swap
  rw [integral_const_mul,integral_const_mul,integral_add hf hs,integral_prod_swap] at two
  linarith only [two,mul_le_mul_of_nonneg_left one hc]
end
end SlabHeat3D.EulerSum
