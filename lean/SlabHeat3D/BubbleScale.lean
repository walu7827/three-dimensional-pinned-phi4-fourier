import SlabHeat3D.BubbleMoments
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

theorem bubble_scale_factor {n B L ε D : ℝ} (hn : 1≤n) (hb : 0≤B)
    (hl : 0≤L) (hw : L≤B*n) (hd : ε^2*n≤D) :
    ε^4*(n+1)*(1+L)^((5:ℝ)/6)≤2*D^2*(1+B)^((5:ℝ)/6)*n^(-((1:ℝ)/6)) := by
  have np : 0<n := by linarith
  have p : ε^4≤D^2/n^2 := by
    rw [le_div_iff₀ (by positivity)]
    have k := pow_le_pow_left₀ (by positivity : 0≤ε^2*n) hd 2
    exact le_trans (le_of_eq (by ring)) k
  have w := Real.rpow_le_rpow (by linarith : 0≤1+L)
    (by linarith : 1+L≤(1+B)*n) (by norm_num : (0:ℝ)≤5/6)
  rw [Real.mul_rpow (by positivity) np.le] at w
  apply (mul_le_mul (mul_le_mul p (by linarith : n+1≤2*n) (by positivity) (by positivity))
    w (by positivity) (by positivity)).trans
  have e : n^((5:ℝ)/6)=n*n^(-((1:ℝ)/6)) := by
    conv_rhs => lhs; rw [←Real.rpow_one n]
    rw [←Real.rpow_add np]
    norm_num
  rw [e]
  exact le_of_eq (by field_simp)

/-- The entire right side of Round 3 (22), with the actual slab bubbles.
Identification of the four-vertex contraction with the integral bounded
in (21) is a separate step. -/
theorem slab_bubble_scale {ν B A D : ℝ} (hν : 0<ν) (hb : 0≤B) (ha : 0≤A) :
    ∃ E C : ℝ, 0<E ∧ 3*E<ν^4 ∧ 0<C ∧
    ∀ (n M : ℕ) [NeZero M], 1≤n → (n:ℝ)≤A*M →
    ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4), ε^2*n≤D →
    ∀ L : ℝ, 0≤L → L≤B*n →
      let U := hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) hε hs
      (162/ν^4)*ε^4*((n:ℝ)+1)*bubbleMoment (slabBubble U) 0 L*
        bubbleMoment (slabBubble U) 1 L≤C*(n:ℝ)^(-((1:ℝ)/6)) := by
  obtain ⟨E,K,p,k,q,h⟩ := slab_bubble_moments hν hb ha
  let F := (162/ν^4)*(6*K)*(6/5*K)
  have fp : 0<F := by unfold F; positivity
  refine ⟨E,1+F*(2*D^2*(1+B)^((5:ℝ)/6)),p,k,by positivity,?_⟩
  intro n M inst hn aspect ε hε he hs bound L l r U
  obtain ⟨_,i,j,m⟩ := h n M aspect ε hε he hs L l r
  have s := bubble_scale_factor (by exact_mod_cast hn : 1≤(n:ℝ)) hb l r bound
  have b := mul_le_mul_of_nonneg_left (mul_le_mul i m j (by positivity : 0≤6*K))
    (by positivity : 0≤(162/ν^4)*ε^4*((n:ℝ)+1))
  rw [mul_assoc _ (bubbleMoment _ 0 L)]
  apply b.trans
  have v := mul_le_mul_of_nonneg_left s fp.le
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [mul_assoc F]
  apply le_trans _ v
  unfold F
  exact le_of_eq (by ring)

end
end SlabHeat3D
