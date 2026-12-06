import SlabHeat3D.FixedReturn
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
variable {ν ℓ T B : ℝ}

private theorem window_triangle {L P target test x y : ℂ} {c r : ℝ}
    (a : dist L (P+x)<r/2) (b : dist (P-target) test≤c) (d : dist test y<r/2) :
    dist (L-target) (x+y)<c+r := by
  rw [dist_eq_norm] at *
  have e : L-target-(x+y)=(P-target-test)+((L-(P+x))+(test-y)) := by ring
  rw [e]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt b
    ((norm_add_le _ _).trans_lt ((add_lt_add a d).trans_eq (add_halves r))))

/-- Combine the actual frequency integrals before estimating. The factor n/N
converts the bulk prefactor exactly inside the common integral. -/
theorem window_error (n : ℕ) (e : ℂ) {L P target test : ℂ} {c r : ℝ}
    {f g k : ℝ → ℂ} (i : Integrable f)
    (a : dist L (P+e*((n:ℂ)+1)*(∫ t,f t))<r/2)
    (b : dist (P-target) test≤c)
    (d : TracksReturn test (e*n) g (r/2))
    (h : ∀ t,k t=f t+((n:ℂ)/(n+1))*g t) :
    TracksReturn (L-target) (e*((n:ℂ)+1)) k (c+r) := by
  have j := d.1.const_mul ((n:ℂ)/(n+1))
  have z : (n:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  refine ⟨(i.add j).congr (ae_of_all _ fun t => (h t).symm),?_⟩
  rw [integral_congr_ae (ae_of_all _ h),integral_add i j,integral_const_mul,mul_add,
    ←mul_assoc (e*((n:ℂ)+1)),show e*((n:ℂ)+1)*((n:ℂ)/(n+1))=e*n by field_simp]
  exact window_triangle a b d.2

/-- Take the size limsup for each fixed test before removing the approximation. -/
theorem size_then_test_limit (x : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (z : ∀ j n,0≤x j n) (t : Tendsto c atTop (𝓝 0))
    (e : ∀ j r,0<r → ∀ᶠ n in atTop,x j n<c j+r) :
    Tendsto (fun j => limsup (x j) atTop) atTop (𝓝 0) := by
  refine squeeze_zero (fun j => ?_) (fun j => ?_) t
  · have b := isBoundedUnder_of_eventually_le ((e j 1 one_pos).mono fun _ h => h.le)
    apply le_limsup_of_le b
    intro v h
    obtain ⟨n,d⟩ := h.exists
    exact (z j n).trans d
  · apply le_of_forall_pos_le_add
    intro r rp
    exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (z j)) ((e j r rp).mono fun _ h => h.le)

end
end SlabHeat3D
