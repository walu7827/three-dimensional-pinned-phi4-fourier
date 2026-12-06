import SlabHeat3D.SlabBubble
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

def bubbleMoment (f : ℝ → ℝ) (j : ℕ) (L : ℝ) := ∫ t in (0:ℝ)..L, t^j*f t

theorem moment_zero_integral {L : ℝ} (p : 0≤L) :
    (∫ t in (0:ℝ)..L, (1+t)^(-((7:ℝ)/6)))=
      6*(1-(1+L)^(-((1:ℝ)/6))) := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-((7:ℝ)/6))) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,by rw [uIcc_of_le (by linarith : 1+(0:ℝ)≤1+L)]; intro h; linarith only [h.1]⟩)]
  norm_num
  ring

theorem moment_one_integral {L : ℝ} (p : 0≤L) :
    (∫ t in (0:ℝ)..L, (1+t)^(-((1:ℝ)/6)))=
      6/5*((1+L)^((5:ℝ)/6)-1) := by
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x^(-((1:ℝ)/6))) 1]
  rw [integral_rpow (Or.inr ⟨by norm_num,by rw [uIcc_of_le (by linarith : 1+(0:ℝ)≤1+L)]; intro h; linarith only [h.1]⟩)]
  norm_num
  ring

theorem bubble_moments {f : ℝ → ℝ} (c : Continuous f) {L K : ℝ} (p : 0≤L) (q : 0≤K)
    (b : ∀ t ∈ Icc 0 L, 0≤f t ∧ f t≤K*(1+t)^(-((7:ℝ)/6))) :
    0≤bubbleMoment f 0 L ∧ bubbleMoment f 0 L≤6*K ∧
    0≤bubbleMoment f 1 L ∧ bubbleMoment f 1 L≤(6/5)*K*(1+L)^((5:ℝ)/6) := by
  have cont (r : ℝ) : ContinuousOn (fun t : ℝ => K*(1+t)^r) (uIcc 0 L) := by
    rw [uIcc_of_le p]
    exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      (fun t ht => Or.inl (by change (1:ℝ)+t≠0; linarith only [ht.1])))
  simp only [bubbleMoment,pow_zero,one_mul,pow_one]
  refine ⟨intervalIntegral.integral_nonneg p (fun t ht => (b t ht).1),?_,
    intervalIntegral.integral_nonneg p (fun t ht => mul_nonneg ht.1 (b t ht).1),?_⟩
  · apply (intervalIntegral.integral_mono_on p (c.intervalIntegrable _ _)
      ((cont (-((7:ℝ)/6))).intervalIntegrable) (fun t ht => (b t ht).2)).trans
    rw [intervalIntegral.integral_const_mul,moment_zero_integral p]
    have h : 0≤K*(1+L)^(-((1:ℝ)/6)) := by positivity
    linarith only [h]
  have k (t) (ht : t ∈ Icc 0 L) : t*f t≤K*(1+t)^(-((1:ℝ)/6)) := by
    have pos : 0<1+t := by linarith only [ht.1]
    have e : (1+t)^(-((1:ℝ)/6))=(1+t)*(1+t)^(-((7:ℝ)/6)) := by
      conv_rhs => lhs; rw [←Real.rpow_one (1+t)]
      rw [←Real.rpow_add pos]
      norm_num
    rw [e,mul_left_comm]
    exact mul_le_mul (by linarith) (b t ht).2 (b t ht).1 pos.le
  apply (intervalIntegral.integral_mono_on p ((continuous_id.mul c).intervalIntegrable _ _)
    ((cont (-((1:ℝ)/6))).intervalIntegrable) k).trans
  rw [intervalIntegral.integral_const_mul,moment_one_integral p]
  linarith only [q]

theorem slab_bubble_moments {ν B A : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E K : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<K ∧
    ∀ (n M : ℕ) [NeZero M], (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (L : ℝ), 0≤L → L≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      0≤bubbleMoment (slabBubble U) 0 L ∧ bubbleMoment (slabBubble U) 0 L≤6*K ∧
      0≤bubbleMoment (slabBubble U) 1 L ∧
        bubbleMoment (slabBubble U) 1 L≤(6/5)*K*(1+L)^((5:ℝ)/6) := by
  obtain ⟨E,K,p,k,q,h⟩ := slab_bubble_decay hν hb ha
  refine ⟨E,K,p,k,q,?_⟩
  intro n M inst aspect ε hε he hs L l r U
  apply bubble_moments (bubble_continuous U) l q.le
  exact fun t ht => ⟨Real.sqrt_nonneg _,h n M aspect ε hε he hs t ht.1 (ht.2.trans r)⟩

end
end SlabHeat3D
