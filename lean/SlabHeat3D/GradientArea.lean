import SlabHeat3D.AnnulusArea
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set
open scoped ENNReal

def SeparatedOn (G : Direction → Direction) (o : Direction) (S : Set Direction) : Prop :=
  ∀ x ∈ S, ∀ y : Direction, ‖y-x‖≤‖x-o‖/32 → ‖x-o‖*‖y-x‖≤8*‖G y-G x‖

theorem gradient_shell_area :
    ∃ K : ℝ, 0≤K ∧ ∀ (G : Direction → Direction) (o w : Direction) (S : Set Direction)
      (r t L : ℝ), 0<r → 0<t → 0≤L → SeparatedOn G o S →
      (∀ x ∈ S, r≤‖x-o‖ ∧ ‖x-o‖≤2*r ∧ t*‖G x-w‖^2≤L*‖x-o‖) →
      volume S≤ENNReal.ofReal (K*L/(t*r)) := by
  obtain ⟨N,cover⟩ := annulus_cover
  refine ⟨2048*(N:ℝ),by positivity,?_⟩
  intro G o w S r t L hr ht hl sep hs
  let a := Real.sqrt (2*L*r/t)
  have pos : 0≤2*L*r/t := by positivity
  have small (x) (hx : x ∈ S) : ‖G x-w‖≤a := by
    apply Real.le_sqrt (norm_nonneg _) pos |>.mpr
    rw [le_div_iff₀ ht]
    have e := mul_le_mul_of_nonneg_left (hs x hx).2.1 hl
    linarith only [e,(hs x hx).2.2]
  have bound : volume S≤ENNReal.ofReal ((N:ℝ)*(2*(16*a/r))^2) := by
    apply cover o r _ hr (by unfold a; positivity) _ (fun x hx => (hs x hx).2.1)
    intro x hx y hy d
    have e := sep x hx y (d.trans (by linarith only [(hs x hx).1]))
    have l : ‖G y-G x‖≤‖G y-w‖+‖G x-w‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (G y-w) (G x-w)
    have k := mul_le_mul_of_nonneg_right (hs x hx).1 (norm_nonneg (y-x))
    rw [le_div_iff₀ hr]
    linarith only [l,k,e,small x hx,small y hy]
  have sq : a^2=2*L*r/t := Real.sq_sqrt pos
  have eq : (N:ℝ)*(2*(16*a/r))^2=2048*(N:ℝ)*L/(t*r) := by
    rw [mul_pow,div_pow,mul_pow,sq]
    field_simp
    ring
  rwa [eq] at bound

theorem dyadic_area {o : Direction} {S : Set Direction} {R A : ℝ} (hr : 0<R) (ha : 0≤A)
    (outer : ∀ x ∈ S, R≤‖x-o‖)
    (bound : ∀ r : ℝ, 0<r →
      volume {x ∈ S | r≤‖x-o‖ ∧ ‖x-o‖≤2*r}≤ENNReal.ofReal (A/r)) :
    volume S≤ENNReal.ofReal (2*A/R) := by
  let r := fun n : ℕ => (2:ℝ)^n*R
  let U := fun n => {x ∈ S | r n≤‖x-o‖ ∧ ‖x-o‖≤2*r n}
  have cover : S ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n,l,g⟩ := exists_nat_pow_near ((one_le_div hr).mpr (outer x hx))
      (show (1:ℝ)<2 by norm_num)
    rw [le_div_iff₀ hr] at l
    rw [div_lt_iff₀ hr,pow_succ] at g
    exact mem_iUnion.mpr ⟨n,hx,l,by unfold r; linarith only [g]⟩
  have term (n : ℕ) : volume (U n)≤ENNReal.ofReal (A/R)*(2:ℝ≥0∞)⁻¹^n := by
    apply (bound (r n) (by unfold r; positivity)).trans
    rw [show A/r n=A/R*((2:ℝ)⁻¹)^n by unfold r; rw [inv_pow]; ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  calc
    _ ≤ ∑' n, volume (U n) := (measure_mono cover).trans (measure_iUnion_le U)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (A/R)*(2:ℝ≥0∞)⁻¹^n := ENNReal.tsum_le_tsum term
    _ = _ := by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,
        show 2*A/R=A/R*2 by ring,ENNReal.ofReal_mul (by positivity)]
      norm_num

theorem gradient_tail_area :
    ∃ K : ℝ, 0≤K ∧ ∀ (G : Direction → Direction) (o w : Direction) (S : Set Direction)
      (R t L : ℝ), 0<R → 0<t → 0≤L → SeparatedOn G o S →
      (∀ x ∈ S, R≤‖x-o‖ ∧ t*‖G x-w‖^2≤L*‖x-o‖) →
      volume S≤ENNReal.ofReal (K*L/(t*R)) := by
  obtain ⟨K,hk,shell⟩ := gradient_shell_area
  refine ⟨2*K,by positivity,?_⟩
  intro G o w S R t L hr ht hl sep hs
  rw [show 2*K*L/(t*R)=2*(K*L/t)/R by ring]
  apply dyadic_area hr (by positivity) (fun x hx => (hs x hx).1)
  intro r hp
  rw [show K*L/t/r=K*L/(t*r) by ring]
  exact shell G o w _ r t L hp ht hl (fun x hx => sep x hx.1)
    (fun x hx => ⟨hx.2.1,hx.2.2,(hs x hx.1).2⟩)

end Dispersion

end
end SlabHeat3D
