import SlabHeat3D.SmoothBulkApproximation
import SlabHeat3D.SmoothBulkBounds
import SlabHeat3D.ClockFixedWindow
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)

/-- R13 (111), (113) in the forward characteristic representation.
The actual and comparison matrices have a common bound independent
of frequency and approximation order. As in R6 (51), the size threshold
for quantization is allowed to depend on the fixed polynomial. -/
theorem smooth_bulk_tail {ν ℓ L B : ℝ} (hν : 0<ν) (hl : 0≤L) (hb : 0≤B)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤L*m n)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ∃ K : ℝ,0≤K ∧
      (∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,∀ η : ℝ,
        ‖energyOp (bulkHessian (hartreeEnergyRoot n (m n) hν unitSpring (he n) hs)
          (packetHessian (wrappedWindow g n) f) B (η/n))‖≤K) ∧
      ∀ η : ℝ,
        let P := bulkFejer ν B η f
        (∀ j x i k,‖slabSymbol (P j) x i k‖≤K) ∧
        (∀ j,∀ᶠ n in atTop,quantizedNorm (P j) n (m n)≤K) ∧
        Tendsto (fun j => matrixSymbolEnergy (fun x i k =>
          branchMatrix (reflectedBulkSymbol ν B η f) x i k-slabSymbol (P j) x i k)) atTop (𝓝 0) ∧
        ∀ δ : ℝ,0<δ → ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
          hsDistance (bulkHessian (hartreeEnergyRoot n (m n) hν unitSpring (he n) hs)
            (packetHessian (wrappedWindow g n) f) B (η/n)) (slabQuantize (P j))<δ := by
  obtain ⟨G,b⟩ := packet_symbol_bounded f.continuous
  have u := fun x hx => (b x hx).trans (le_abs_self G)
  have bp := mul_nonneg hb (abs_nonneg G)
  have hm := clock_transverse_growth hl m aspect
  have small : ∀ᶠ n in atTop,3*ε n<ν^4 := by
    have t := (flight_coupling_limits he scale).1.const_mul (3:ℝ)
    rw [mul_zero] at t
    exact t.eventually_lt_const (by positivity)
  refine ⟨4*(B*|G|)+1,by positivity,?_,?_⟩
  · filter_upwards [small,wrapped_unit g hg,eventually_gt_atTop 0] with n hn v np
    exact ⟨hn,fun η => (original_bulk_bound hν hb f (abs_nonneg G) u (he n) hn v np η).trans
      (by linarith)⟩
  -- Only the auxiliary sequence is filled in at the unused finite prefix.
  let e := fun n => if 3*ε n<ν^4 then ε n else 0
  have p (n) : 0≤e n := by unfold e; split; exact he n; exact le_rfl
  have s (n) : 3*e n<ν^4 := by
    unfold e
    split
    · assumption
    · rw [mul_zero]; positivity
  have t : Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) :=
    scale.congr' (small.mono fun n h => by simp [e,h])
  have same (n : ℕ) (a d : ℝ) (h : a=d) (pa : 0≤a) (pd : 0≤d)
      (sa : 3*a<ν^4) (sd : 3*d<ν^4) :
      hartreeEnergyRoot n (m n) hν unitSpring pa sa=
      hartreeEnergyRoot n (m n) hν unitSpring pd sd := by subst d; rfl
  intro η P
  have v := smooth_bulk_approximation hν p s t hm g hg f hf hb η
  refine ⟨fun j x i k => ((bulk_fejer_comparison hν η hb (abs_nonneg G) u f.continuous).1
    j x i k).trans (by linarith),fun j => bulk_quantized_bound hν hb f (abs_nonneg G) u η j m,
    v.1,?_⟩
  intro δ hd
  filter_upwards [v.2.eventually_lt_const hd] with j hj
  have d := (smooth_bulk_hs hν p s t hm g hg f hf hb η (P j)).2.sqrt
  change limsup (fun n => hsDistance
    (bulkHessian (hartreeEnergyRoot n (m n) hν unitSpring (p n) (s n))
      (packetHessian (wrappedWindow g n) f) B (η/n)) (slabQuantize (P j))) atTop<δ at hj
  have z := d.eventually_lt_const (lt_of_eq_of_lt d.limsup_eq.symm hj)
  filter_upwards [small,z] with n hn h
  refine ⟨hn,?_⟩
  rw [same n (ε n) (e n) (by simp [e,hn]) (he n) (p n) hn (s n)]
  exact h

end
end SlabHeat3D
