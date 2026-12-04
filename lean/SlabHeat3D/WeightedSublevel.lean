import SlabHeat3D.CornerSublevel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set
open scoped ENNReal

/-- Quadratic decay in the sublevel parameter is summable against a
linear volume estimate. This version also works for arbitrary subsets. -/
theorem weighted_layers {S : Set Direction} {q : Direction → ℝ} {A K : ℝ}
    (ha : 0≤A) (hk : 0≤K) (hq : ∀ x ∈ S, 1≤q x)
    (area : ∀ L : ℝ, 1≤L → volume {x ∈ S | q x≤L}≤ENNReal.ofReal (K*L))
    {g : Direction → ℂ} (bound : ∀ x ∈ S, ‖g x‖≤A/(q x)^2) :
    (∫⁻ x in S, ENNReal.ofReal ‖g x‖) ≤ ENNReal.ofReal (4*A*K) := by
  let U := fun n : ℕ => {x ∈ S | (2:ℝ)^n≤q x ∧ q x≤2^(n+1)}
  have cover : S ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n,l,r⟩ := exists_nat_pow_near (hq x hx) (show (1:ℝ)<2 by norm_num)
    exact mem_iUnion.mpr ⟨n,hx,l,r.le⟩
  have term (n : ℕ) : (∫⁻ x in U n, ENNReal.ofReal ‖g x‖)≤
      ENNReal.ofReal (2*A*K)*(2:ℝ≥0∞)⁻¹^n := by
    have h := area (2^(n+1)) (one_le_pow₀ (by norm_num))
    have v : volume (U n)≤ENNReal.ofReal (K*2^(n+1)) :=
      (measure_mono (fun x hx => ⟨hx.1,hx.2.2⟩ :
        U n ⊆ {x ∈ S | q x≤2^(n+1)})).trans h
    have l : (∫⁻ x in U n, ENNReal.ofReal ‖g x‖)≤
        ∫⁻ _x in U n, ENNReal.ofReal (A/((2:ℝ)^n)^2) := by
      apply setLIntegral_mono measurable_const
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      exact (bound x hx.1).trans (div_le_div_of_nonneg_left ha (by positivity)
        (pow_le_pow_left₀ (by positivity) hx.2.1 2))
    rw [lintegral_const,Measure.restrict_apply_univ] at l
    apply (l.trans (mul_le_mul_right v _)).trans
    rw [←ENNReal.ofReal_mul (by positivity),
      show A/((2:ℝ)^n)^2*(K*2^(n+1))=2*A*K*((2:ℝ)⁻¹)^n by
        rw [inv_pow,pow_succ]; field_simp; ring,
      ENNReal.ofReal_mul (show 0≤2*A*K by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  apply ((lintegral_mono_set cover).trans (lintegral_iUnion_le U _)).trans
  apply (ENNReal.tsum_le_tsum term).trans
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,
    show 4*A*K=2*A*K*2 by ring,ENNReal.ofReal_mul (show 0≤2*A*K by positivity)]
  norm_num

def outerZone (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction)
    (b : Control) (δ : ℝ) (u : Control) (t : ℝ) : Set Direction :=
  {x | dist (u,x) (b,0)<δ ∧
    (‖x-c u‖≤coreRadius t ∨ 4*|meanCurv f s (u,c u)|≤‖x-c u‖)}

def gradientCost (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction)
    (u : Control) (w : Direction) (t : ℝ) (x : Direction) :=
  if ‖x-c u‖≤coreRadius t then 1
  else 1+t*‖planeGrad f s u x-w‖^2/‖x-c u‖

theorem outer_weighted {f : PlanePoint → ℝ} {s : ℝ} {b : Control} {c : Control → Direction}
    {δ K : ℝ} (hk : 0<K)
    (area : ∀ (u : Control) (w : Direction) (t L : ℝ), 0<t → 0≤L →
      volume (SlowZone f s c b δ u w t L)≤ENNReal.ofReal (K*(1+L)*t^(-((2:ℝ)/3))))
    (u : Control) (w : Direction) {t A : ℝ} (ht : 0<t) (ha : 0≤A)
    {S : Set Direction} (sub : S ⊆ outerZone f s c b δ u t)
    {g : Direction → ℂ} (bound : ∀ x ∈ S, ‖g x‖≤A/(gradientCost f s c u w t x)^2) :
    (∫⁻ x in S, ENNReal.ofReal ‖g x‖) ≤ ENNReal.ofReal (4*A*(K*t^(-((2:ℝ)/3)))) := by
  apply weighted_layers ha (by positivity) _ _ bound
  · intro x _
    unfold gradientCost
    split
    · exact le_rfl
    · exact le_add_of_nonneg_right (by positivity)
  · intro L hl
    have k : {x ∈ S | gradientCost f s c u w t x≤L} ⊆ SlowZone f s c b δ u w t (L-1) := by
      rintro x ⟨hx,e⟩
      refine ⟨(sub hx).1,?_⟩
      by_cases r : ‖x-c u‖≤coreRadius t
      · exact Or.inl r
      refine Or.inr ⟨(sub hx).2.resolve_left r,?_⟩
      rw [gradientCost,if_neg r] at e
      have p := (core_scale ht).1.trans (lt_of_not_ge r)
      apply (div_le_iff₀ p).mp
      linarith only [e]
    apply ((measure_mono k).trans (area u w t (L-1) ht (by linarith))).trans
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by ring)

end Dispersion

end
end SlabHeat3D
