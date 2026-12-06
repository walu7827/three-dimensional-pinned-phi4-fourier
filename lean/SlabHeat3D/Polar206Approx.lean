import SlabHeat3D.Polar206Width
import SlabHeat3D.Polar206Grid
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Sym" => SlabWave → Matrix Bool Bool ℂ

theorem symbol_bound206 {F : Sym} (c : ∀ i j,Continuous (fun k => F k i j))
    (r : ∀ k i j,conj (F (-k) i j)=F k i j) :
    ∃ C : ℝ,0≤C ∧ ∀ (n M : ℕ) [NeZero M],
      ‖(sampled205 F : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖≤C := by
  have a : Continuous (fun k => ∑ i,∑ j,‖F k i j‖) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (c i j).norm
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuousOn
  refine ⟨2*|C|,by positivity,fun n M _ => multiplier_norm205 (abs_nonneg C) _
    (fun k => F (gridPoint 0 k).2) (sampled_action205 F r) ?_⟩
  intro k i j
  let w := (gridPoint 0 k).2
  have u : ‖F w i j‖≤∑ x,∑ y,‖F w x y‖ :=
    (single_le_sum (f:=fun y => ‖F w i y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (single_le_sum (f:=fun x => ∑ y,‖F w x y‖) (fun _ _ => by positivity) (Finset.mem_univ i))
  exact u.trans ((le_abs_self _).trans ((b w trivial).trans (le_abs_self C)))

private theorem real_norm206 (A : G) (P : SpatialPolynomial) {d : ℝ} (hd : 0≤d)
    (b : ∀ v,cLength ((complexStiffness A-P.matrix) *ᵥ v)≤d*cLength v) :
    ‖A-real_poly206 P‖≤d := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro x
  change ‖toLpLin 2 2 (A-real_poly206 P) x‖≤_
  rw [toLpLin_apply,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  have u := b (fun i => (x.ofLp i:ℂ))
  simp only [cLength,cMass,Complex.norm_real] at u
  refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)) u
  apply pow_le_pow_left₀ (norm_nonneg _)
  have v := Complex.abs_re_le_norm (((complexStiffness A-P.matrix) *ᵥ
    (fun j => (x.ofLp j:ℂ))) i)
  simpa [mulVec,dotProduct,complexStiffness,real_poly206] using v

local notation "S" => Sample205 ν 0
/-- Approximate Z uniformly by trigonometric polynomials. Taking real
parts on real data preserves the error and the same band width. -/
theorem exchange_approx206 (p : 0<ν) : Approx205
    (comap (fun u : S => u.ε) (𝓝 0)) (fun _ => phaseDepth205) (fun _ => phaseDepth205)
    (fun u => Z206 (n:=u.n) (M:=u.M) ν) (fun _ => Z206 ν) := by
  let Z := fun u : S => Z206 (n:=u.n) (M:=u.M) ν
  obtain ⟨C,cp,b⟩ := symbol_bound206 (exchange_cont206 p) (exchange_real206 p)
  refine ⟨⟨C,cp,Eventually.of_forall fun u => ⟨b u.n u.M,b u.n u.M⟩⟩,?_⟩
  intro δ h
  let F := fun x : PacketPoint => exchange206 ν x.2
  obtain ⟨P,a⟩ := spatial_density F (fun i j => (exchange_cont206 p i j).comp continuous_snd)
    (fun _ => rfl) (half_pos h)
  obtain ⟨r,w⟩ := width206 P
  refine ⟨r,Eventually.of_forall fun u => ?_⟩
  have q : ‖Z u-real_poly206 P‖≤δ := by
    apply real_norm206 _ _ h.le
    intro v
    have g := spatial_grid_error (complexStiffness (Z u)) F
      (sampled_action205 _ (exchange_real206 p)) P (half_pos h).le a v
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at g
  exact ⟨_,_,w u.n u.M,q,q⟩

end
end SlabHeat3D.EulerSum
