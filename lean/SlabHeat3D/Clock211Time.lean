import SlabHeat3D.Clock211Cut
import SlabHeat3D.SlotIdentity
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
variable {n M : ℕ} [NeZero M] {ε B : ℝ} (a : 0≤ε)
open scoped ContDiff
local notation "G" => gibbs n M ν 1 ε

include p a in
/-- The original reversed pairing on [0,Bn] on the clock of (212). -/
theorem source_clock211 (hn : 0<n) (hb : 0≤B) (η : ℝ)
    {f : Phase n M → ℂ} (hf : MemLp f 2 G) :
    sourceRead ν 1 ε (B*n) (η/n) f =
      ∫ r in (0:ℝ)..B, portPhase η (B-r)*clockPair ν 1 ε B f r := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [source_read_time p zero_le_one a hn _ (mul_nonneg hb hn'.le) hf]
  let F := fun t => portPhase (η/n) t*truePair ν 1 ε f t
  have e (r : ℝ) : portPhase η (B-r)*clockPair ν 1 ε B f r =
      (((n:ℝ)/slabVolume n M:ℝ):ℂ)*F (n*(B-r)) := by
    have t : portPhase η (B-r)=portPhase (η/n) (n*(B-r)) := by
      unfold portPhase
      rw [show η/↑n*(↑n*(B-r))=η*(B-r) by field_simp]
    rw [t,clockPair,Complex.real_smul]
    exact mul_left_comm ..
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun r => F (n*r)) B,sub_self,sub_zero,
    intervalIntegral.integral_comp_mul_left F hn'.ne',mul_zero,mul_comm (n:ℝ) B,Complex.real_smul]
  change (∫ t in (0:ℝ)..B*n,F t)/_ = _
  push_cast
  have nz : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  field_simp

include p a in
/-- (102) controls the change of time weight, including the finite-board factor. -/
theorem source_clock_error211 (hn : 0<n) (hb : 0≤B) (η : ℝ)
    {f : Phase n M → ℂ} (hf : MemLp f 2 G) {g : ℝ → ℂ} (hg : Continuous g) :
    ‖sourceRead ν 1 ε (B*n) (η/n) f -
      (∫ r in (0:ℝ)..B,g r*clockPair ν 1 ε B f r)‖^2 ≤
      (∫ r in (0:ℝ)..B,‖portPhase η (B-r)-g r‖^2)*
        ((n:ℝ)/(n+1)*testPower ν 1 ε f) := by
  obtain ⟨c,b⟩ := clock_pair_square p zero_le_one a hn hf hb
  have w := (phase_smooth211 B η).continuous
  have m {v : ℝ → ℂ} (t : Continuous v) : MemLp v 2 (volume.restrict (Ioc 0 B)) :=
    (memLp_two_iff_integrable_sq_norm t.aestronglyMeasurable).mpr
      ((t.norm.pow 2).intervalIntegrable (μ:=volume) 0 B).1
  rw [source_clock211 p a hn hb η hf,←intervalIntegral.integral_sub
    (f:=fun r => portPhase η (B-r)*clockPair ν 1 ε B f r)
    (g:=fun r => g r*clockPair ν 1 ε B f r)
    ((w.mul c).intervalIntegrable ..) ((hg.mul c).intervalIntegrable ..)]
  simp_rw [←sub_mul]
  simp_rw [intervalIntegral.integral_of_le hb] at b ⊢
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  simp_rw [norm_mul]
  exact (real_pair_square (m (w.sub hg)).norm (m c).norm).trans
    (mul_le_mul_of_nonneg_left b (integral_nonneg fun _ => sq_nonneg _))

end
end SlabHeat3D.EulerSum
