import SlabHeat3D.MixedTripleProjection
import SlabHeat3D.MixedLagBound
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- R14 (121). Retain the ordered product for each coordinate of the remaining legs. -/
theorem mixed_integral (A Y : S → J → ℝ) (hR : 0<R) {b : Site n M → ℝ → ℝ} (hb : ∀ i,MemLp (b i) 2 μ) :
    (∑ x,(∫ s,weightedFeature b (mixedFeature U A Y) x s ∂μ)^2)≤
      ∫ z,weightedLagForm b (mixedStationary U A Y) z ∂(μ).prod μ := by
  let L := fun i j p => mixedStationary U A Y i j p - mixedProjected U A Y i j p
  have sym (i j : S) (s t : ℝ) : L i j (s,t)=L j i (t,s) := by
    simp only [L,mixedStationary,mixedProjected]
    rw [mixed_swap U s t,mixed_swap U s t,dotProduct_comm (oneCoefficientFlow U s (A i)),
      dotProduct_comm (oneCoefficientFlow U s (Y i))]
  have pos (k : ℕ) (t : Fin k → ℝ) (ht : ∀ a,0≤t a) :
      0≤∑ a,∑ c,weightedLagForm b L (t a,t c) := by
    have p := mixed_projection hν he hs A Y (fun a : Fin k × S => t a.1)
      Prod.snd (fun a => ht a.1) (fun a => b a.2 (t a.1))
    rw [Fintype.sum_prod_type] at p
    simp_rw [show ∀ f : Fin k × S → ℝ,(∑ x,f x)=∑ a,∑ i,f (a,i) from fun f => Fintype.sum_prod_type f] at p
    refine le_trans p (le_of_eq (sum_congr rfl fun a _ => ?_))
    unfold weightedLagForm
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      by simp only [L,mixedStationary,mixedProjected]; ring
  have h := lag_weighted_nonneg hR hb
    (fun i j => (mixed_stationary_cont U A Y i j).sub (mixed_projected_cont U A Y i j)) sym pos
  have e : weightedLagForm b L = fun z =>
      weightedLagForm b (mixedStationary U A Y) z-weightedLagForm b (mixedProjected U A Y) z := by
    funext z; simp only [weightedLagForm,L,mul_sub,sum_sub_distrib]
  change 0≤∫ z,weightedLagForm b L z ∂(μ).prod μ at h
  rw [e,integral_sub (lag_product_integrable hb (mixed_stationary_cont U A Y))
    (lag_product_integrable hb (mixed_projected_cont U A Y)),sub_nonneg] at h
  rw [integrated_features hb _ (mixed_feature_cont U A Y)]
  have e' : mixedProjected U A Y=fun i j z =>
      ∑ x,mixedFeature U A Y i x z.1*mixedFeature U A Y j x z.2 :=
    funext fun i => funext fun j => funext (mixed_feature_dot U A Y i j)
  rwa [←e']
variable (e : Site n M ≃ Site n M) (y : Site n M → Site n M) (c : Bool)
local notation "A₀" => lagRow44 U false ∘ e
local notation "Y₀" => lagRow44 U c ∘ y
local notation "F₀" => mixedFeature U (A₀) (Y₀)
variable {C : ℝ}
local notation "cost" => 26*(mixedCost44 ν C*(1/ν^2)^2)

theorem mixed_real_bound (hR : 0<R) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {b : Site n M → ℝ → ℝ} (hb : ∀ i,MemLp (b i) 2 μ) :
    (∑ x,(∫ s,weightedFeature b (F₀) x s ∂μ)^2)≤
      (cost)*(∫ s,∑ i,b i s^2 ∂μ) := by
  apply (mixed_integral hν he hs _ _ hR hb).trans
  have cp := mixed_cost_pos (ν:=ν) hc
  apply mixed_schur (integrable_finset_sum _ (fun i _ => (hb i).integrable_sq))
    (fun t => sum_nonneg fun _ _ => sq_nonneg _)
    (lag_product_integrable hb (mixed_stationary_cont U _ _)) (by positivity)
  intro s a t d
  let L := fun i j => lagCov U (s-t) (e i) (e j)
  let N := fun i j => mixedLag U s t (lagRow44 U c (y i)) (lagRow44 U c (y j))
  have row (i) : (∑ j,L i j^2)≤(1/ν^2)^2 :=
    (Equiv.sum_comp e (fun j => lagCov U (s-t) (e i) j^2)).le.trans
      (lag_square_rows hν zero_le_one he hs (s-t) (e i)).1
  have col (j) : (∑ i,L i j^2)≤(1/ν^2)^2 :=
    (Equiv.sum_comp e (fun i => lagCov U (s-t) i (e j)^2)).le.trans
      (lag_square_rows hν zero_le_one he hs (s-t) (e j)).2
  have v := mixed_row_bound (fun i => b i s) (fun i => b i t) L N
    (show 0≤mixedCost44 ν C*mixedWeight (s,t) by unfold mixedWeight; positivity)
    (fun i j => mixed_lag_bound hν he hs hc decay a d c (y i) (y j)) row col
  simp only [weightedLagForm,mixedStationary,Function.comp_apply,mixed_position_lag]
  exact v.trans_eq (by ring)

end
end SlabHeat3D.EulerSum
