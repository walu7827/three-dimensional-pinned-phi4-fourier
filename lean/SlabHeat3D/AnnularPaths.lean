import SlabHeat3D.AnnularFront
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem norm_from_error {u v : ℂ} {D : ℝ} (h : ‖u-v‖≤D) : ‖u‖≤‖v‖+D :=
  by linarith only [norm_sub_norm_le u v,h]

private theorem path_bound {n : ℕ} (V : ℕ → ℂ) (b q : ℂ) {L d : ℝ}
    (lp : 0<L) (dp : 0<d) (gap : d≤‖frontA V b q (n/5+1)‖)
    (fb : ‖frontB V b q (n/5+1)‖≤L)
    (col : ∀ j,j≤n → ∀ a,‖columnFactor V b q (n/5) j a‖≤L*2)
    (i j : Fin (n+1)) (p : ℕ) (a c : Bool) :
    ‖pathAmplitude V b q i j p a c‖≤(L*2)^2/d^2*((L/d)^2)^p := by
  simp only [pathAmplitude,norm_mul,norm_div,norm_pow]
  have ap := dp.trans_le gap
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ dp.le gap 2)
    rw [sq]
    exact mul_le_mul (col _ (by omega) a) (col _ (by omega) c) (norm_nonneg _) (by positivity)
  · exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (div_le_div₀ lp.le fb dp gap) 2) p

/-- Q is chosen before the free face gap and bath bound. Thus the
physical dispersion may be thickened after fixing the annulus. -/
theorem uniform_annular_paths {ν : ℝ} (hν : 0<ν) :
    ∃ Q : ℝ,1<Q ∧ ∀ K δ : ℝ,0<K → 0<δ →
    ∃ E L : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<L ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (b q : ℂ),q≠0 → ‖q‖≤Q → ‖q⁻¹‖≤Q → ‖b‖≤K → δ≤‖1-b*q‖ →
      let V := cutMassContrast hν hε hs n M
      δ/2≤‖frontA V b q (n/5+1)‖ ∧
      ∀ (i j : Fin (n+1)) (p : ℕ) (a c : Bool),
        ‖pathAmplitude V b q i j p a c‖≤(L*2)^2/(δ/2)^2*((L/(δ/2))^2)^p := by
  let e := ν^4/6
  have ep : 0<e := by unfold e; positivity
  have sm : 3*e<ν^4 := by unfold e; linarith only [show 0<ν^4 by positivity]
  obtain ⟨Q,H,hq,hH,mass⟩ := physical_annulus_budget hν sm
  refine ⟨Q,hq,?_⟩
  intro K δ kp dp
  let T := 2*(1+K)
  have tp : 0<T := by unfold T; positivity
  let E := min e (min ((1/2)/H) ((δ/2/T)/H))
  let L := 1+K*Q+Q^2+δ
  have qp := zero_lt_one.trans hq
  have lp : 0<L := by unfold L; positivity
  have ee : E≤e := min_le_left ..
  refine ⟨E,L,by unfold E; positivity,lt_of_le_of_lt (by linarith only [ee]) sm,lp,?_⟩
  intro n M inst ε hε he hs b q nz hi lo bk free V
  obtain ⟨f,t⟩ := mass n M ε hε (he.trans ee) hs
  have u : H*ε≤1/2 := by
    rw [mul_comm]; exact (le_div_iff₀ hH).mp (he.trans ((min_le_right ..).trans (min_le_left ..)))
  have v : T*frontBudget Q V (n/5+1)≤δ/2 := by
    apply (mul_le_mul_of_nonneg_left f tp.le).trans
    rw [mul_comm T,mul_comm H]
    exact (le_div_iff₀ tp).mp ((le_div_iff₀ hH).mp (he.trans ((min_le_right ..).trans (min_le_right ..))))
  have err (s : ℕ) (h : s≤n/5+1) := annular_front_error hq.le V (n/5) (f.trans u) bk nz lo hi s h
  have gap : δ/2≤‖frontA V b q (n/5+1)‖ := by
    have w := ((err _ le_rfl).1.trans v)
    rw [norm_sub_rev] at w
    linarith only [w,free,norm_sub_norm_le (1-b*q) (frontA V b q (n/5+1))]
  have prod : ‖b*q‖≤K*Q := by rw [norm_mul]; exact mul_le_mul bk hi (norm_nonneg _) kp.le
  have fr (s : ℕ) (h : s≤n/5+1) : ‖frontA V b q s‖≤L ∧ ‖frontB V b q s‖≤L := by
    obtain ⟨x,y⟩ := err s h
    unfold L
    constructor
    · linarith only [norm_from_error (x.trans v),norm_sub_le (1:ℂ) (b*q),norm_one (α:=ℂ),prod,dp,sq_nonneg Q]
    · have z : ‖q^2‖≤Q^2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hi _
      linarith only [norm_from_error (y.trans v),norm_sub_le (b*q) (q^2),prod,z,dp]
  refine ⟨gap,?_⟩
  apply path_bound V b q lp (by positivity) gap (fr _ le_rfl).2
  intro j jn a
  let s := min j (n/5+1)
  have tm : tailBudget Q V s (j-s)≤1/2 := (t j jn).trans u
  obtain ⟨x,y⟩ := fr s (min_le_right ..)
  cases a <;> simp only [columnFactor,Bool.false_eq_true,if_false,if_true,norm_mul]
  · exact mul_le_mul x (wave_tail_bound hq.le V hi _ _ tm) (norm_nonneg _) lp.le
  · exact mul_le_mul y (wave_tail_bound hq.le V lo _ _ tm) (norm_nonneg _) lp.le

end
end SlabHeat3D
