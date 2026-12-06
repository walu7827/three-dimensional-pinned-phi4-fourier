import SlabHeat3D.ShortAverage
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]

theorem short_root_error {p q C ε : ℝ} (hq : 0≤q) (hc : 0≤C) (he : 0≤ε)
    (h : |p-q|≤C*ε) :
    Real.sqrt p≤Real.sqrt q+Real.sqrt C*Real.sqrt ε := by
  rw [←Real.sqrt_mul hc]
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have t := (abs_le.mp h).2
  rw [add_sq,Real.sq_sqrt hq,Real.sq_sqrt (mul_nonneg hc he)]
  linarith [show 0≤2*Real.sqrt q*Real.sqrt (C*ε) by positivity]

private theorem short_collect {C b m q r t : ℝ}
    (hc : 0≤C) (hb : 0≤b) (hm : 0≤m) (hq : 0≤q) (hr : 0≤r) (ht : 0≤t) :
    r*((2+b)*t*C)+b*(m+Real.sqrt C*q)≤
      ((2+b)*C+b+b*Real.sqrt C)*(m+q+r*t) := by
  let K := (2+b)*C+b+b*Real.sqrt C
  have h : 0≤(2+b)*C := by positivity
  have g : 0≤b*Real.sqrt C := by positivity
  have x : (2+b)*C≤K := by unfold K; linarith
  have y : b≤K := by unfold K; linarith
  have z : b*Real.sqrt C≤K := by unfold K; linarith
  have e := add_le_add (mul_le_mul_of_nonneg_right x (mul_nonneg hr ht))
    (add_le_add (mul_le_mul_of_nonneg_right y hm) (mul_le_mul_of_nonneg_right z hq))
  change _≤K*_
  linarith only [e]

theorem short_window_rate (n : ℕ) {β ε ξ : ℝ} (hb : 0≤β) (he : 0≤ε) :
    Real.sqrt (β*n/((n:ℝ)+1))≤Real.sqrt β ∧
    shortRate n ε (β*n) ξ≤(2+Real.sqrt β)*(ε+Real.sqrt (1/((n:ℝ)+1))+|ξ|) := by
  have t : Real.sqrt (β*n/((n:ℝ)+1))≤Real.sqrt β := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
    nlinarith
  refine ⟨t,?_⟩
  unfold shortRate
  have p := Real.sqrt_nonneg (1/((n:ℝ)+1))
  have q := Real.sqrt_nonneg β
  nlinarith [mul_le_mul_of_nonneg_left t (add_nonneg (abs_nonneg ξ) he),
    mul_nonneg p q,abs_nonneg ξ]

/-- With T = β n, the only unevaluated term is the harmonic mean
square. The next paragraph of R14 bounds it using three marked legs. -/
theorem r14_short_reduction {ι : Type*} [Fintype ι] (a : ι → DiagramShape)
    (ν L β : ℝ) (hν : 0<ν) (hb : 0≤β) :
    ∃ K : ℝ,0≤K ∧ ∀ (n M : ℕ) [NeZero M] (ε ξ R : ℝ)
      (he : 0≤ε) (hs : 3*ε<ν^4) (X : ∀ i,(a i).Input n M),
      0<n → 1≤R → R≤β*n → (∀ i,(X i).admissible) → (∀ i,(X i).Bounded L) →
      let U := hartreeEnergyRoot n M hν zero_le_one he hs
      let Z := diagramSum a X U
      (∀ x,Z (slabReflection x)= -Z x) →
      ‖sourceRead ν 1 ε (β*n) ξ Z‖≤K*(
        Real.sqrt (slabPower (referenceGibbs U) (harmonicMean U R Z))+
        Real.sqrt ε+R*(ε+Real.sqrt (1/((n:ℝ)+1))+|ξ|)) := by
  obtain ⟨C,hc,h⟩ := r14_short_average a ν L hν
  let b := Real.sqrt β
  have bp : 0≤b := Real.sqrt_nonneg _
  refine ⟨(2+b)*C+b+b*Real.sqrt C,by positivity,?_⟩
  intro n M _ ε ξ R he hs X hn hr rt ok bd U Z odd
  have rp : 0<R := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨m,d,e⟩ := h n M ε (β*n) ξ R he hs X hn rp rt ok bd odd
  have g := source_read_bound hν zero_le_one he hn ξ (rp.le.trans rt) m
  have p := short_root_error (slabPower_nonneg _ _) hc he e
  obtain ⟨t,w⟩ := short_window_rate (ξ:=ξ) n hb he
  have l := d.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w hc) rp.le)
  have u := g.trans (mul_le_mul t p (Real.sqrt_nonneg _) bp)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add l u).trans
    (short_collect hc bp (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) rp.le (by positivity)))

end
end SlabHeat3D.EulerSum
