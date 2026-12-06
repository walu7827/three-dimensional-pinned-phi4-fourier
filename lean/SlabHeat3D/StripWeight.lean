import SlabHeat3D.ZoomWeight
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def stripWeight (w : Direction → ℂ) (o e n : Direction) (g : ℝ → ℝ) (x y : ℝ) :=
  w (levelPath o e n g x+y • n)

theorem ray_amplitude {w : Direction → ℂ} {A B : ℝ} (h : PlaneWeight w A B)
    {o n : Direction} (hn : coordinate n) {a b : ℝ}
    (inside : ∀ y ∈ Icc a b, ‖o+y • n‖≤2) :
    (∀ y : ℝ, ContDiffAt ℝ 1 (fun v => w (o+v • n)) y) ∧
    (∀ y ∈ Icc a b, ‖w (o+y • n)‖≤A) ∧
    ∀ y ∈ Icc a b, ‖deriv (fun v => w (o+v • n)) y‖≤B := by
  refine ⟨fun y => h.smooth.contDiffAt.comp y (by fun_prop),fun y hy => h.size _ (inside y hy),?_⟩
  intro y hy
  have d : HasDerivAt (fun v : ℝ => o+v • n) n y := by
    simpa only [one_smul] using (((hasDerivAt_id' y).smul_const n).const_add o)
  have q := ((h.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y d).deriv
  exact (congrArg norm q).le.trans (h.slope _ (inside y hy) n hn)

theorem strip_weight {F : Direction → ℝ} {s ρ r A B a b : ℝ} {y o e n : Direction}
    {g : ℝ → ℝ} {j : Bool} {w : Direction → ℂ}
    (hr : 0<r) (hs : 0<s) (h : OscPatch F s (typePatch y ρ) e n j)
    (seg : LevelSegment F (typePatch y ρ) o e n g 0 a b)
    (inside : ∀ x ∈ Icc a b, ∀ z ∈ Icc (-r) r,
      levelPath o e n g x+z • n ∈ typePatch y ρ) (amp : PlaneWeight w A B) :
    StripData F (typePatch y ρ) o e n g a b r A B (25*B) (stripWeight w o e n g) := by
  let P := levelPath o e n g
  have k := fun x hx => graph_curvature hs h seg (x := x) hx
  have c : ContinuousOn P (Icc a b) := fun x hx => (k x hx).1.continuousAt.continuousWithinAt
  have m (x) (hx : x ∈ Icc a b) : P x ∈ typePatch y ρ := by
    simpa only [P,zero_smul,add_zero] using inside x hx 0 ⟨by linarith,hr.le⟩
  have axes (x) (hx : x ∈ Icc a b) : coordinate e ∧ coordinate n := by
    rcases (h.normal _ (m x hx)).axes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [coordinate]
  have trace : (fun x => stripWeight w o e n g x 0)=w ∘ P := by
    funext x
    simp [stripWeight,P]
  refine ⟨seg,inside,?_,?_,?_,?_⟩
  · exact amp.smooth.continuous.comp_continuousOn
      ((c.comp continuous_fst.continuousOn (fun _ hx => hx.1)).add
        (continuous_snd.continuousOn.smul continuousOn_const))
  · intro x hx
    obtain ⟨p,q,v⟩ := ray_amplitude amp (axes x hx).2 (fun z hz => (inside x hx z hz).1)
    exact ⟨fun z _ => p z,q,v⟩
  · intro x hx
    rw [trace]
    exact amp.smooth.contDiffAt.comp x ((k x hx).1.of_le le_top)
  · intro x hx
    rw [trace]
    obtain ⟨I,_,sub,sg,_,_⟩ := seg.domain
    have d : HasDerivAt P (e+deriv g x • n) x := by
      simpa only [P,levelPath,one_smul] using ((((hasDerivAt_id' x).smul_const e).const_add o).add
        (((sg x (sub hx)).differentiableAt (by simp)).hasDerivAt.smul_const n))
    rw [((amp.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x d).deriv,
      map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    have l := amp.slope _ (m x hx).1 e (axes x hx).1
    have v := mul_le_mul (k x hx).2.1 (amp.slope _ (m x hx).1 n (axes x hx).2)
      (norm_nonneg _) (by norm_num)
    linarith only [l,v]

end Dispersion

end
end SlabHeat3D
