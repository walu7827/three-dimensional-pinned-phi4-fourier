import SlabHeat3D.CornerPiece
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter
open scoped ContDiff

theorem combine_corners (J : Finset AngularPoint) (χ : AngularPoint → AngularPoint → ℂ)
    (good : ∀ p ∈ J, ∀ g : AngularPoint → ℂ, ContDiff ℝ ∞ g →
      AngularPiece (fun x => g x*χ p x)) :
    ∃ P, AngularPiece P ∧ ∀ p ∈ J, ∀ x, χ p =ᶠ[𝓝 x] (fun _ => 1) →
      P =ᶠ[𝓝 x] (fun _ => 1) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨_,angular_zero,by simp⟩
  | @insert o J _ ih =>
    obtain ⟨P,h,one⟩ := ih (fun p hp => good p (Finset.mem_insert_of_mem hp))
    have k := good o (Finset.mem_insert_self _ _) (fun x => 1-P x) (contDiff_const.sub h.smooth)
    refine ⟨_,h.add k,?_⟩
    intro p hp x hx
    rcases Finset.mem_insert.mp hp with rfl|a
    · filter_upwards [hx] with y hy
      change χ p y=1 at hy
      simp only [hy,mul_one]
      ring
    · filter_upwards [one p a x hx] with y hy
      change P y=1 at hy
      simp [hy]

/-- One joint cutoff covers all stationary rank-one angles throughout
a compact positive mass interval. The velocity is fixed by stationarity
on this set, so the construction needs no velocity truncation. -/
theorem cover_corners {a d : ℝ} (ha : 0<a) :
    ∃ P, AngularPiece P ∧ ∀ p ∈ cornerSet a d, P =ᶠ[𝓝 p] (fun _ => 1) := by
  classical
  choose! χ one good using (fun p hp => corner_piece (d := d) ha p hp)
  let V := fun p => {x | χ p =ᶠ[𝓝 x] (fun _ => 1)}
  have near (p) (hp : p ∈ cornerSet a d) : V p ∈ 𝓝 p :=
    isOpen_setOf_eventually_nhds.mem_nhds (one p hp)
  obtain ⟨J,sub,cover⟩ := (corner_compact ha).elim_nhds_subcover V near
  obtain ⟨P,h,k⟩ := combine_corners J χ (fun p hp => good p (sub p hp))
  refine ⟨P,h,?_⟩
  intro p hp
  obtain ⟨x,hx,m⟩ := Set.mem_iUnion₂.mp (cover hp)
  exact k x hx p m

end Dispersion

end
end SlabHeat3D
