import SlabHeat3D.BathSquares

/-! The fixed-time Itô correction for a single original face heat. The only
non-pathwise input is quadratic variation of its own equilibrium Brownian port. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ProbabilityTheory BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

private def taggedWork (T : ℝ≥0) (v f : ℝ → ℝ) (side : Bool) (N : ℕ) : ℝ :=
  let τ := realHeatGrid T N
  ∑ k ∈ Finset.range N, v (if side then τ (k+1) else τ k) * ∫ u in τ k..τ (k+1), f u

private theorem taggedWork_tendsto (T : ℝ≥0) {v f : ℝ → ℝ} (hv : Continuous v) (hf : Continuous f)
    (side : Bool) : Tendsto (taggedWork T v f side) atTop (𝓝 (∫ u in (0:ℝ)..T, v u*f u)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=(T:ℝ))).exists_bound_of_continuousOn hf.continuousOn
  apply Metric.tendsto_atTop.mpr
  intro e he
  let b := e/((T:ℝ)+1)
  let a := b/(|C|+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a*(|C|+1) = b := by dsimp [a]; field_simp [show |C|+1 ≠ 0 by positivity]
  have heb : b*((T:ℝ)+1) = e := by dsimp [b]; field_simp [show (T:ℝ)+1 ≠ 0 by positivity]
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc (0:ℝ) (T:ℝ)) hv.continuousOn) a ha
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).eventually_lt_const hδ)
  refine ⟨max K 1,?_⟩
  intro N hN
  let τ := realHeatGrid T N
  have h0 : τ 0=0 := by simp [τ,realHeatGrid,uniformHeatGrid]
  have hn0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT : τ N=T := by simp [τ,realHeatGrid,uniformHeatGrid]; field_simp
  have hmem (k) (hk : k ≤ N) : τ k ∈ Icc (0:ℝ) T :=
    ⟨h0 ▸ τ.monotone (Nat.zero_le k),hT ▸ τ.monotone hk⟩
  let r := fun k => if side then τ (k+1) else τ k
  let J := fun k => ∫ u in τ k..τ (k+1), v u*f u
  let B := fun k => v (r k)*(∫ u in τ k..τ (k+1), f u)
  have hJ : ∑ k ∈ Finset.range N, J k = ∫ u in (0:ℝ)..T, v u*f u := by
    simpa only [J,h0,hT] using intervalIntegral.sum_integral_adjacent_intervals (a:=τ) (n:=N)
      (fun k _ => (hv.mul hf).intervalIntegrable (μ:=volume) (τ k) (τ (k+1)))
  have hcell (k) (hk : k<N) : |B k-J k| ≤ b*(τ (k+1)-τ k) := by
    have hku := τ.monotone (Nat.le_succ k)
    have h1 : IntervalIntegrable (fun u => v (r k)*f u) volume (τ k) (τ (k+1)) := (continuous_const.mul hf).intervalIntegrable ..
    have h2 : IntervalIntegrable (fun u => v u*f u) volume (τ k) (τ (k+1)) := (hv.mul hf).intervalIntegrable ..
    have hid : B k-J k = ∫ u in τ k..τ (k+1), v (r k)*f u-v u*f u := by
      rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul]
    rw [hid,← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a:=τ k) (b:=τ (k+1)) (C:=b)
      (f:=fun u => v (r k)*f u-v u*f u) (by
        intro u hu'; rw [uIoc_of_le hku] at hu'
        have hx : u ∈ Icc (0:ℝ) T := ⟨(hmem _ hk.le).1.trans hu'.1.le,hu'.2.trans (hmem _ hk).2⟩
        have hr : r k ∈ Icc (τ k) (τ (k+1)) := by dsimp [r]; split <;> constructor <;> first | exact hku | rfl
        have hlen : τ (k+1)-τ k = (T:ℝ)/N := by simp [τ,realHeatGrid,uniformHeatGrid]; ring
        have hd := hu (r k) ⟨(hmem _ hk.le).1.trans hr.1,hr.2.trans (hmem _ hk).2⟩ u hx
          (by rw [Real.dist_eq,abs_lt]; have h := hK N ((le_max_left ..).trans hN); constructor <;> linarith [hr.1,hr.2,hu'.1,hu'.2])
        change ‖v (r k)*f u-v u*f u‖ ≤ _
        rw [Real.norm_eq_abs,← sub_mul,abs_mul]
        exact (mul_le_mul (le_of_lt hd) ((hC u hx).trans (le_abs_self _)) (abs_nonneg _) ha.le).trans
          (by nlinarith [hab]))
    rwa [abs_of_nonneg (sub_nonneg.mpr hku)] at hbd
  change dist (∑ k ∈ Finset.range N, B k) _ < e
  rw [Real.dist_eq,← hJ,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans_lt
  apply (Finset.sum_le_sum (fun k hk => hcell k (Finset.mem_range.mp hk))).trans_lt
  rw [← Finset.mul_sum,Finset.sum_range_sub,hT,h0,sub_zero]; linarith

def forwardPortHeat (ν g ε d : ℝ) (i : BathPort M) (T : ℝ≥0) (N : ℕ) (z : PreparedSample n M) : ℝ :=
  let τ := uniformHeatGrid T N
  ∑ k ∈ Finset.range N, portAmp d i * faceMomentum ν g ε d (τ k) i z *
    (portBrownian i (τ (k+1)) z - portBrownian i (τ k) z)

def forwardPortTarget (ν g ε d : ℝ) (i : BathPort M) (T : ℝ≥0) (z : PreparedSample n M) : ℝ :=
  let X := microPath ν g ε d z
  faceRecordHeat ν g ε T X i + (∫ u in (0:ℝ)..T, portP i (X u)^2) - (portAmp d i)^2/2*(T:ℝ)

theorem forwardPortHeat_dyadic (hn : 0 < n) {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g)
    (hε : 0 ≤ ε) (d : ℝ) (i : BathPort M) (T : ℝ≥0) :
    ∀ᵐ z ∂preparedLaw n M ν g ε, Tendsto (fun j : ℕ => forwardPortHeat ν g ε d i T (2^j) z)
      atTop (𝓝 (forwardPortTarget ν g ε d i T z)) := by
  filter_upwards [portQuadraticSum_dyadic_ae (n:=n) hν hg hε i T] with z hq
  let X := microPath ν g ε d z
  let p := fun u => portP i (X u)
  let F := fun u => portGrad ν g ε i (X u)
  let W := fun u : ℝ => portBrownian i u.toNNReal z
  let I := bathImpulse ν g ε d z i
  let a := portAmp d i
  have hc : Continuous X := (preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal
  have hp : Continuous p := (continuous_apply _).comp (continuous_snd.comp hc)
  have hF : Continuous F := (portGrad_continuous ν g ε i).comp hc
  have hW : Continuous W := (continuous_brownian (z.2 i)).comp continuous_real_toNNReal
  have hpow : Tendsto (fun j : ℕ => 2^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have H (N : ℕ) : forwardPortHeat ν g ε d i T N z =
      symmetricPortHeat ν g ε d z i (realHeatGrid T N) N +
      (taggedWork T p p false N + taggedWork T p p true N)/2 +
      a/2*(taggedWork T W (F+p) true N - taggedWork T W (F+p) false N) -
      a^2/2 * portQuadraticSum i T N z := by
    let τ := realHeatGrid T N
    let u := uniformHeatGrid T N
    have hu (k) : (τ k).toNNReal = u k := Real.toNNReal_coe
    have htime (k : ℕ) : (k:ℝ≥0)*(T/N) + T/N = u (k+1) := by simp [u,uniformHeatGrid,add_mul]
    have he (k : ℕ) : bathIncrement i ((k:ℝ≥0)*(T/N)) (T/N) z = W (τ (k+1))-W (τ k) := by
      simp only [W,hu,bathIncrement,htime]; rfl
    have hI (k : ℕ) : I (τ (k+1))-I (τ k) = a*(W (τ (k+1))-W (τ k)) - ∫ v in τ k..τ (k+1), p v := by
      have h := intervalIntegral.integral_interval_sub_left (hp.intervalIntegrable (μ:=volume) 0 (τ (k+1)))
        (hp.intervalIntegrable (μ:=volume) 0 (τ k))
      dsimp only [I,bathImpulse,a,W,p,X] at *
      linarith only [h]
    have hpstep (k : ℕ) : p (τ (k+1))-p (τ k) = a*(W (τ (k+1))-W (τ k)) - ∫ v in τ k..τ (k+1), (F+p) v := by
      have h1 := prepared_bathImpulse hn hν hg hε d z i (show 0 ≤ τ (k+1) from NNReal.coe_nonneg _)
      have h2 := prepared_bathImpulse hn hν hg hε d z i (show 0 ≤ τ k from NNReal.coe_nonneg _)
      change I (τ (k+1)) = p _ - p 0 + ∫ v in (0:ℝ)..τ (k+1), F v at h1
      change I (τ k) = p _ - p 0 + ∫ v in (0:ℝ)..τ k, F v at h2
      have h3 := intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable (μ:=volume) 0 (τ (k+1)))
        (hF.intervalIntegrable (μ:=volume) 0 (τ k))
      simp only [Pi.add_apply,intervalIntegral.integral_add (hF.intervalIntegrable ..) (hp.intervalIntegrable ..)]
      linarith only [h1,h2,h3,hI k]
    unfold forwardPortHeat symmetricPortHeat taggedWork portQuadraticSum bathSquares
    simp only [Bool.false_eq_true,if_false,if_true]
    rw [← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp only [← show τ = realHeatGrid T N from rfl,← show u = uniformHeatGrid T N from rfl,he]
    have hpgrid (j : ℕ) : faceMomentum ν g ε d (u j) i z = p (τ j) := by
      simp only [p,X,microPath,portP,hu,faceMomentum]
    have hwgrid (j : ℕ) : portBrownian i (u j) z = W (τ j) := by simp only [W,hu]
    rw [hpgrid,hwgrid,hwgrid]
    change a * p (τ k) * (W (τ (k+1))-W (τ k)) = (p (τ k)+p (τ (k+1)))/2*(I (τ (k+1))-I (τ k)) +
      (p (τ k)*(∫ v in τ k..τ (k+1), p v) + p (τ (k+1))*(∫ v in τ k..τ (k+1),p v))/2 +
      a/2*(W (τ (k+1))*(∫ v in τ k..τ (k+1),(F+p) v)-W (τ k)*(∫ v in τ k..τ (k+1),(F+p) v)) -
      a^2/2*(W (τ (k+1))-W (τ k))^2
    rw [hI]
    linear_combination -(a*(W (τ (k+1))-W (τ k))/2)*(hpstep k)
  have hS := (symmetricPortHeat_tendsto hn hν hg hε d z i T).comp hpow
  have hL := (taggedWork_tendsto T hp hp false).comp hpow
  have hR := (taggedWork_tendsto T hp hp true).comp hpow
  have hU := (taggedWork_tendsto T hW (hF.add hp) true).comp hpow
  have hV := (taggedWork_tendsto T hW (hF.add hp) false).comp hpow
  have Hlim := ((hS.add ((hL.add hR).div_const 2)).add ((hU.sub hV).const_mul (a/2))).sub (hq.const_mul (a^2/2))
  simp only [Function.comp_def,← H, sub_self,mul_zero,add_zero] at Hlim
  convert Hlim using 1
  congr 1
  unfold forwardPortTarget
  simp only [sq]; dsimp only [a,p,X]
  ring

end
end SlabHeat3D
