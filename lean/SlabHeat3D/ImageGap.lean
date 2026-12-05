import SlabHeat3D.PhysicalForcingLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Macroscopic distance of image j to the next wall in its direction.
Between collisions exactly one index has distance strictly between 0 and 1. -/
def rayGap (d X T : ℝ) (s : Bool) (k : ℝ) (j : ℕ) :=
  firstSpan (firstWall s k) X+j-normalTravel d k*T

theorem scaled_image_gap (P : FlightData n) (hn : 0<n) (j : ℕ) (t : ℝ) :
    firstSpan (imageWall P.wall j) (flightCenter P j t/n)=
      rayGap P.d (P.b/n) (t/n) P.s P.k j := by
  have nz : (n:ℝ)≠0 := by positivity
  induction j with
  | zero =>
    rw [rayGap,←first_speed P.d P.s,flightCenter,imageCenter,imageWall]
    change firstSpan P.wall _=firstSpan P.wall _+_ - waveSign P.wall*_ * _
    cases P.wall <;> simp [firstSpan,waveSign] <;> ring
  | succ j ih =>
    have e : flightCenter P (j+1) t=2*wallRow n (imageWall P.wall j)-flightCenter P j t := by
      rw [flightCenter,flightCenter,imageCenter,pow_succ]
      ring
    rw [e,imageWall,show rayGap P.d (P.b/n) (t/n) P.s P.k (j+1)=
      rayGap P.d (P.b/n) (t/n) P.s P.k j+1 by unfold rayGap; push_cast; ring,←ih]
    cases imageWall P.wall j <;> simp [firstSpan,wallRow] <;> field_simp <;> ring

private theorem span_isometry (w : Bool) (x y : ℝ) :
    |firstSpan w x-firstSpan w y|=|x-y| := by
  cases w <;> simp [firstSpan,abs_sub_comm]

theorem other_image_far (P : FlightData n) (hn : 0<n) {j i : ℕ} (hi : i≠j)
    {δ t : ℝ} (h : rayGap P.d (P.b/n) (t/n) P.s P.k j ∈ Set.Icc δ (1-δ))
    (r : ℝ) (hr : r ∈ Set.Icc 0 (n:ℝ)) : δ*n≤|r-flightCenter P i t| := by
  have p : (0:ℝ)<n := by positivity
  have a : r/n ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hr.1 p.le,(div_le_one p).mpr hr.2⟩
  let w := imageWall P.wall i
  have b : firstSpan w (r/n) ∈ Set.Icc (0:ℝ) 1 := by
    cases w <;> simp only [firstSpan,Bool.false_eq_true,if_false,if_true,Set.mem_Icc] <;>
      constructor <;> linarith [a.1,a.2]
  rw [←le_div_iff₀ p,show |r-flightCenter P i t|/n=|(r-flightCenter P i t)/n| by rw [abs_div,abs_of_pos p],sub_div,←span_isometry w,
    scaled_image_gap P hn]
  rcases lt_or_gt_of_ne hi with e|e
  · have z : (i:ℝ)+1≤j := by exact_mod_cast e
    apply le_trans _ (le_abs_self _)
    unfold rayGap at h ⊢
    linarith [h.2,b.1]
  · have z : (j:ℝ)+1≤(i:ℝ) := by exact_mod_cast e
    apply le_trans _ (neg_le_abs _)
    unfold rayGap at h ⊢
    linarith [h.1,b.2]

theorem active_image_interior (P : FlightData n) (hn : 0<n) {j : ℕ}
    {δ t : ℝ} (h : rayGap P.d (P.b/n) (t/n) P.s P.k j ∈ Set.Icc δ (1-δ)) :
    δ*n≤flightCenter P j t ∧ flightCenter P j t≤(n:ℝ)-δ*n := by
  rw [←scaled_image_gap P hn] at h
  have p : (0:ℝ)<n := by positivity
  have e : flightCenter P j t/n ∈ Set.Icc δ (1-δ) := by
    cases w : imageWall P.wall j <;> rw [w] at h <;>
      simp only [firstSpan,Bool.false_eq_true,if_false,if_true,Set.mem_Icc] at h ⊢ <;>
      constructor <;> linarith [h.1,h.2]
  exact ⟨(le_div_iff₀ p).mp e.1,by linarith [(div_le_iff₀ p).mp e.2]⟩

end
end SlabHeat3D
