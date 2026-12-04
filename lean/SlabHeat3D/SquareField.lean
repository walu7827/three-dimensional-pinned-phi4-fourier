import SlabHeat3D.SquareRootLevel
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter
namespace SquarePatch
variable {F : Direction → ℝ} {s ρ L : ℝ} {y o e n : Direction} {j : Bool}
  (H : SquarePatch F s y ρ o e n j L)
include H

theorem field_line {x : ℝ} (hx : |x|≤L) :
    ∃ d : ℝ → ℝ, (∀ z, |z|≤L →
      HasDerivAt (fun q => s*dir F n (frame o e n x q)) (d z) z) ∧
      (∀ z, |z|≤L → ContinuousAt d z) ∧ (∀ z, |z|≤L → 1/8≤|d z|) ∧
      ∀ z, |z|≤L → |d z|≤3 := by
  let P := frame o e n x
  refine ⟨fun z => s*hess F (P z) n n,fun z hz =>
    along_normal_field (o := o+x • e) (H.patch.jets _ (H.room x z hx hz)).smooth,?_,
    fun z hz => (H.patch.normal _ (H.room x z hx hz)).lower,
    fun z hz => (H.patch.normal _ (H.room x z hx hz)).upper⟩
  intro z hz
  have a : HasDerivAt P n z := by
    simpa only [P,frame,one_smul] using (((hasDerivAt_id' z).smul_const n).const_add (o+x • e))
  have k := along_quadratic (g := P) (d := fun _ => n)
    (H.patch.jets _ (H.room x z hx hz)).smooth a (hasDerivAt_const z n)
  exact continuousAt_const.mul k.continuousAt

theorem tangent_move {x : ℝ} (hx : |x|≤L) :
    |s*dir F n (frame o e n x 0)-s*dir F n (frame o e n 0 0)|≤3*|x| := by
  have mem (t) (ht : |t|≤L) : o+t • e ∈ typePatch y ρ := by
    simpa [frame] using H.room t 0 ht (by simpa using H.pos.le)
  simp only [frame,zero_smul,add_zero]
  simpa only [zero_smul,add_zero] using square_move (f := fun t => s*dir F n (o+t • e))
    (d := fun t => s*hess F (o+t • e) e n)
    (fun t ht => along_normal_field (H.patch.jets _ (mem t ht)).smooth)
    (fun t ht => (H.patch.normal _ (mem t ht)).mixed) hx

theorem far_field (hs : 0<s) (big : L/64≤|s*dir F n (frame o e n 0 0)|)
    {x q : ℝ} (hx : |x|≤L/1024) (hq : |q|≤L/1024) :
    L/128/s≤|dir F n (frame o e n x q)| := by
  have p := H.pos
  have k : |x|≤L := by linarith
  obtain ⟨d,a,_,_,b⟩ := H.field_line k
  have t := abs_le.mp (H.tangent_move k)
  have v := abs_le.mp (square_move a b (show |q|≤L by linarith))
  rw [div_le_iff₀ hs,mul_comm,←abs_of_pos hs,←abs_mul]
  rcases le_abs.mp big with u|u
  · exact le_abs.mpr (Or.inl (by linarith only [hx,hq,t,v,u,p]))
  · exact le_abs.mpr (Or.inr (by linarith only [hx,hq,t,v,u,p]))

theorem near_root (hs : 0<s) (small : |s*dir F n (frame o e n 0 0)|<L/64)
    {x : ℝ} (hx : |x|<L/512) :
    ∃ q, |q|≤L/4 ∧ dir F n (frame o e n x q)=0 := by
  have p := H.pos
  have k : |x|≤L := by linarith
  obtain ⟨d,a,c,b,_⟩ := H.field_line k
  obtain ⟨q,hq,eq⟩ := square_zero p a c b (by
    have t := abs_le.mp (H.tangent_move k)
    exact abs_lt.mpr (by constructor <;> linarith only [abs_lt.mp small,hx,t,p]))
  exact ⟨q,hq,(mul_eq_zero.mp eq).resolve_left hs.ne'⟩
end SquarePatch

end Dispersion

end
end SlabHeat3D
