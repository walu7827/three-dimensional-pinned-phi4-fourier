import SlabHeat3D.QuantPeak
import SlabHeat3D.Matrix197Decay

/-!
# Quantitative decay of the return kernel (operator norm, time window explicit)

`kernel_decay_q`: with `E,c` independent of `B`, for every `B≥0`, `n≤AM`, `ε≤E`,
`‖K(t)‖≤F e^{c(1+B)}(1+t)^{-7/6}` on `t≤Bn` (`F=readingScale(ν)²ν^{-4}`), from
`slab_position_decay_q` and `kernel_norm197`.
-/

namespace SlabHeat3D.EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

theorem kernel_decay_q {ν A : ℝ} (p : 0<ν) (ha : 0≤A) :
    ∃ E c : ℝ,0<E ∧ 3*E<ν^4 ∧ 0 ≤ c ∧ ∀ B : ℝ,0 ≤ B →
    ∀ (n M : ℕ) [NeZero M],(n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4) (t : ℝ),0≤t → t≤B*n → ∀ b : Bool,
      ‖kernel197 (hartreeEnergyRoot n M p zero_le_one hε hs) t b‖ ≤
        (readingScale ν)^2*(1/ν^2)^2*(Real.exp (c*(1+B))*(1+t)^(-((7:ℝ)/6))) := by
  obtain ⟨E,c,ep,sm,hc,decay⟩ := slab_position_decay_q p ha
  refine ⟨E,c,ep,sm,hc,fun B hb n M _ hA ε hε he hs t ht hw b => ?_⟩
  exact (kernel_norm197 p hε hs ht b).trans (mul_le_mul_of_nonneg_left
    (decay B hb n M hA ε hε he hs t ht hw) (by positivity))

end
end SlabHeat3D.EulerSum
