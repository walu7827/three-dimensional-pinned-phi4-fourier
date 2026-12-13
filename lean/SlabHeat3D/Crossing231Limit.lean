import SlabHeat3D.Crossing231Error
import SlabHeat3D.Crossing231Rays
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
open scoped ComplexConjugate SchwartzMap FourierTransform
variable {ν ℓ r : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hr : 0<r)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (hg1 : (∫ u,‖g u‖^2)=1)
local notation "U" => fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n)
local notation "H" => fun n => covariance230 (U n) (r/ε n^2)
local notation "z" => fun n q s => frameLabel n (m n) q s
local notation "v" => fun n q s => slabPacket (wrappedWindow g n) (z n q s)

variable {B : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ}
  {K : ℝ} (p : 0≤K) (b : ∀ᶠ n in atTop,PairBound (B n) K)
  {f : PacketPoint → Bool → ℂ}
local notation "F" => fun n q s => test231 (B n) (H n) (wrappedWindow g n) (z n q s)

include scale hm hl hr hg hg1 b in
theorem branch231 (s : Bool)
    (d : ∀ᵐ q ∂frameLaw,Tendsto (fun n => diagonal231 (B n) (wrappedWindow g n) (z n q s))
      atTop (𝓝 (f (framePoint q) s))) :
    ∀ᵐ q ∂frameLaw,Tendsto (fun n => F n q s)
      atTop (𝓝 (spin231 ν ℓ r (framePoint q) s*f (framePoint q) s)) := by
  filter_upwards [d,rays231 hν he hs scale hm hl hr g hg hg1 s] with q a l
  let c := spin231 ν ℓ r (framePoint q) s
  have e := l.const_mul K
  rw [mul_zero] at e
  have j : Tendsto (fun n => F n q s-c*diagonal231 (B n) (wrappedWindow g n) (z n q s))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e
    filter_upwards [b,wrapped_unit g hg1] with n bn u
    exact test_error231 bn u (H n) (z n q s) c
  have v' := j.add (a.const_mul c)
  rw [zero_add] at v'
  exact v'.congr fun n => sub_add_cancel _ _

include scale hm hl hr hg hg1 b p in
/-- Common trace step of (231). Each of the two specific tests still
has to supply its bound and its diagonal polarization expectation.
The full matrix need not converge in operator norm. -/
theorem volume_limit231
    (d : ∀ s,∀ᵐ q ∂frameLaw,Tendsto (fun n =>
      diagonal231 (B n) (wrappedWindow g n) (z n q s)) atTop (𝓝 (f (framePoint q) s))) :
    Tendsto (fun n => reversedQuadraticTrace (bracket230 (U n) (r/ε n^2)) (B n)) atTop
      (𝓝 ((1/2:ℂ)*(∫ q,∑ s,spin231 ν ℓ r (framePoint q) s*f (framePoint q) s ∂frameLaw))) := by
  have w : Tendsto (fun n => ∫ q,∑ s,F n q s ∂frameLaw) atTop
      (𝓝 (∫ q,∑ s,spin231 ν ℓ r (framePoint q) s*f (framePoint q) s ∂frameLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun n =>
        (frame_average_integral (test_cont231 (B n) (H n) (wrappedWindow g n))).1.aestronglyMeasurable
    · filter_upwards [b,wrapped_unit g hg1] with n bn u
      refine ae_of_all _ fun q => (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (g:=fun _ => K*(1/2)) fun s _ =>
        test_bound231 bn p u (covariance_bound230 hν (he n) (hs n) _) (z n q s)).trans_eq ?_
      rw [Fintype.sum_bool]
      ring
    · filter_upwards [ae_all_iff.mpr (fun s => branch231 hν he hs scale hm hl hr g hg hg1 b s
        (d s))] with q l
      exact tendsto_finset_sum _ (fun s _ => l s)
  apply (w.const_mul (1/2:ℂ)).congr'
  filter_upwards [wrapped_unit g hg1] with n u
  exact (trace231 u (B n) (U n) (r/ε n^2)).symm

end
end SlabHeat3D
