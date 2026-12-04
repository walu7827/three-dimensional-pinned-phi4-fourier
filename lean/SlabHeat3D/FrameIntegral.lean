import SlabHeat3D.SquareGraph
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem frame_coordinates {e n : Direction} (ha : axesPair e n) (o p : Direction) :
    ∃ x q, frame o e n x q=p := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨p.2-o.2,p.1-o.1,by ext <;> simp [frame,ex,ey]⟩
  · exact ⟨p.1-o.1,p.2-o.2,by ext <;> simp [frame,ex,ey]⟩

theorem frame_fubini {e n : Direction} (ha : axesPair e n) (o : Direction)
    {k : Direction → ℂ} (i : Integrable k) :
    (∫ p, k p)=∫ x : ℝ, ∫ q : ℝ, k (frame o e n x q) := by
  rw [←integral_add_left_eq_self k o]
  have h : Integrable (fun p => k (o+p)) ((volume : Measure ℝ).prod volume) := i.comp_add_left o
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · erw [integral_prod_symm _ h]
    congr 1
    funext x
    congr 1
    funext q
    congr 1
    ext <;> simp [frame,ex,ey]
  · erw [integral_prod _ h]
    congr 1
    funext x
    congr 1
    funext q
    congr 1
    ext <;> simp [frame,ex,ey]

theorem restrict_line {r : ℝ} (hr : 0≤r) {f : ℝ → ℂ} (h : ∀ x, r < |x| → f x=0) :
    (∫ x, f x)=∫ x in (-r)..r, f x := by
  rw [intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => h x (lt_of_not_ge fun k => hx (abs_le.mp k)))).symm

/-- First translate the plane and permute axes. Translation of each
fiber is performed after Fubini, so only the relevant graph values matter. -/
theorem frame_integral {e n o : Direction} {h r : ℝ} (ha : axesPair e n)
    (hh : 0≤h) (hr : 0≤r) {k : Direction → ℂ} (i : Integrable k)
    (zero : ∀ p, h<‖p-o‖ → k p=0) (g : ℝ → ℝ)
    (room : ∀ x ∈ Icc (-h) h, h+|g x|≤r) :
    (∫ p, k p)=∫ x in (-h)..h, ∫ q in (-r)..r, k (levelPath o e n g x+q • n) := by
  rw [frame_fubini ha o i,restrict_line hh (f := fun x => ∫ q, k (frame o e n x q)) (by
    intro x hx
    have z (q : ℝ) := zero (frame o e n x q)
      (by rw [frame_norm ha]; exact hx.trans_le (le_max_left _ _))
    simp only [z,integral_zero])]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by linarith)] at hx
  dsimp only
  rw [←integral_add_left_eq_self (fun q => k (frame o e n x q)) (g x)]
  have eq (q : ℝ) : levelPath o e n g x+q • n=frame o e n x (g x+q) := by
    unfold levelPath frame
    rw [add_smul,add_assoc (o+x • e)]
  simp only [eq]
  apply restrict_line hr
  intro q hq
  apply zero
  rw [frame_norm ha]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  have t := abs_sub_le (g x+q) 0 (g x)
  simp only [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] at t
  linarith only [room x hx,t,hq]

end Dispersion

end
end SlabHeat3D
