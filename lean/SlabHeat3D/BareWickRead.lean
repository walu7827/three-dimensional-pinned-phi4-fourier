import SlabHeat3D.BareDiagonalTime
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

theorem bare_pair_error_integral {A B : Sym}
    (a : ∀ i j,Continuous (fun x => A x i j)) (b : ∀ i j,Continuous (fun x => B x i j))
    (X : ℝ) {h : PacketPoint → ℂ} (c : Continuous h) {r : ℝ}
    (q : ∀ k : SlabWave,∀ i j,‖A (X,k) i j-B (X,k) i j‖≤r) :
    ‖(∫ k,h (X,k)*barePolarRead A true (X,k) ∂waveLaw)-
      (∫ k,h (X,k)*barePolarRead B true (X,k) ∂waveLaw)‖≤
      (∫ k : SlabWave,‖h (X,k)‖ ∂waveLaw)*(4*r) := by
  have v : Continuous (fun k : SlabWave => h (X,k)) := c.comp (continuous_const.prodMk continuous_id)
  have i : Integrable (fun k => h (X,k)*barePolarRead A true (X,k)) waveLaw :=
    bare_wave_integrable ((c.mul (bare_polar_cont a true)).comp (continuous_const.prodMk continuous_id))
  have j : Integrable (fun k => h (X,k)*barePolarRead B true (X,k)) waveLaw :=
    bare_wave_integrable ((c.mul (bare_polar_cont b true)).comp (continuous_const.prodMk continuous_id))
  have m : Integrable (fun k : SlabWave => ‖h (X,k)‖*(4*r)) waveLaw :=
    (v.norm.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←integral_sub i j,←integral_mul_const]
  apply norm_integral_le_of_norm_le m
  filter_upwards with k
  change ‖h (X,k)*barePolarRead A true (X,k)-h (X,k)*barePolarRead B true (X,k)‖≤_
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (bare_polar_error (q k)) (norm_nonneg _)

/-- R9 (77) on a fixed short interval. Take the periodic volume limit
first. The remaining tolerance multiplies only the test's wave L¹ norm
and a numerical constant, independently of the chosen polynomial. -/
theorem bare_wick_read {ν : ℝ} (hν : 0<ν) (L : ℝ) {f : Sym}
    (hf : ∀ i j,Continuous (fun x => f x i j))
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] (hm : Tendsto m atTop atTop)
    {κ : Type} [Fintype κ] (Q : κ → SlabMode)
    (sym : ∀ x i j,slabSymbol Q (reverseWave x) j i=slabSymbol Q x i j)
    {r : ℝ} (rp : 0<r) (X : ℝ)
    (q : ∀ k : SlabWave,∀ i j,‖bareIntegralSymbol ν L f (X,k) i j-slabSymbol Q (X,k) i j‖<r)
    {ι : Type} [Fintype ι] (T : ι → ScalarMode) :
    ∀ᶠ n in atTop,
      ‖normalWickPair (n:=n) (M:=m n) (fixedBoard (branchPolynomial T) X) (fixedBoard Q X)-
        (∫ k : SlabWave,scalarPolynomial T (X,k)*(∫ t in Ioc 0 L,bareDiagonal ν f t (X,k)) ∂waveLaw)‖<
        r+(∫ k : SlabWave,‖scalarPolynomial T (X,k)‖ ∂waveLaw)*(4*r) := by
  let A : Sym := fun x => slabSymbol Q x
  have v := fixed_wick_limit hm T Q X (f:=A) (fun _ _ _ => rfl) sym
  have b := bare_pair_error_integral (A:=A) (B:=bareIntegralSymbol ν L f)
    (slab_symbol_continuous Q) (bare_integral_cont hν L hf) X (scalar_polynomial_cont T)
    (r:=r) (fun k i j => (norm_sub_rev _ _).le.trans (q k i j).le)
  simp_rw [←bare_diagonal_time hν L hf]
  filter_upwards [Metric.tendsto_nhds.mp v r rp] with n e
  rw [dist_eq_norm] at e
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add_of_lt_of_le e b)

end
end SlabHeat3D
