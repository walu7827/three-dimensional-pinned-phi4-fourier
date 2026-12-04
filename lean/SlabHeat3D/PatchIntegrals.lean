import SlabHeat3D.StripWeight
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem weighted_strip_decay {F : Direction → ℝ} {s τ r A B a b ρ : ℝ}
    {y o e n : Direction} {j : Bool} {g : ℝ → ℝ} {w : Direction → ℂ}
    (hab : a≤b) (ht : 1≤τ) (hr : 0<r) (hs : 0<s) (ha : 0≤A) (hb : 0≤B)
    (h : OscPatch F s (typePatch y ρ) e n j)
    (seg : LevelSegment F (typePatch y ρ) o e n g 0 a b)
    (inside : ∀ x ∈ Icc a b, ∀ z ∈ Icc (-r) r, levelPath o e n g x+z • n ∈ typePatch y ρ)
    (amp : PlaneWeight w A B) :
    let J := fun x => ∫ z in (-r)..r, carrier τ (F (levelPath o e n g x+z • n))*
      w (levelPath o e n g x+z • n)
    IntervalIntegrable J volume a b ∧
    ‖∫ x in a..b, J x‖≤stripCost s r (b-a) A B (25*B)*τ^(-((2:ℝ)/3)) := by
  have data := strip_weight hr hs h seg inside amp
  exact ⟨strip_integrable hab hr hs h data τ,stationary_strip_decay hab ht hr hs ha hb
    (by positivity) h data⟩

theorem weighted_away_decay {F : Direction → ℝ} {s τ a b l u δ A B ρ : ℝ}
    {y o e n : Direction} {j : Bool} {w : Direction → ℂ}
    (hab : a≤b) (hlu : l≤u) (ht : 0<τ) (hd : 0<δ)
    (h : OscPatch F s (typePatch y ρ) e n j)
    (inside : ∀ x ∈ Icc a b, ∀ z ∈ Icc l u, o+x • e+z • n ∈ typePatch y ρ)
    (away : ∀ x ∈ Icc a b, ∀ z ∈ Icc l u, δ≤|dir F n (o+x • e+z • n)|)
    (amp : PlaneWeight w A B) :
    let J := fun x => ∫ z in l..u, carrier τ (F (o+x • e+z • n))*w (o+x • e+z • n)
    IntervalIntegrable J volume a b ∧
    ‖∫ x in a..b, J x‖≤4*(τ*δ)⁻¹*(A+(u-l)*B)*(b-a) := by
  have hn : coordinate n := by
    rcases (h.normal _ (inside a (Set.left_mem_Icc.mpr hab) l (Set.left_mem_Icc.mpr hlu))).axes with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [coordinate]
  have ray (x) (hx : x ∈ Icc a b) :=
    ray_amplitude amp hn (fun z hz => (inside x hx z hz).1)
  let P := fun p : Direction => o+p.1 • e+p.2 • n
  have cp : Continuous P := by unfold P; fun_prop
  have f : ContinuousOn F (typePatch y ρ) :=
    fun z hz => (h.jets z hz).smooth.continuousAt.continuousWithinAt
  have c : Continuous (carrier τ) := by unfold carrier; fun_prop
  have q : ContinuousOn (fun p => carrier τ (F (P p))*w (P p)) (Icc a b ×ˢ Icc l u) :=
    (c.comp_continuousOn (f.comp cp.continuousOn (fun _ hz => inside _ hz.1 _ hz.2))).mul
      (amp.smooth.continuous.comp cp).continuousOn
  refine ⟨(closed_rectangle_fubini hab hlu
    (w := fun x z => carrier τ (F (P (x,z)))*w (P (x,z))) q).1,?_⟩
  exact away_rectangle (P := fun x => o+x • e) hab hlu ht hd h inside away
    (fun x hx z _ => (ray x hx).1 z)
    (fun x hx => line_budget_bound hlu ((ray x hx).2.1 _ (Set.right_mem_Icc.mpr hlu))
      (ray x hx).2.2)

end Dispersion

end
end SlabHeat3D
