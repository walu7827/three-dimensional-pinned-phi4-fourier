import SlabHeat3D.PhaseRank
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Filter

def Stationary (m : ℝ) (v z : RealTriple) : Prop := ∀ u, first m v z u=0

theorem stationary_iff (m : ℝ) (v z : RealTriple) :
    Stationary m v z ↔ v=(Real.sin z.1/wave m z,Real.sin z.2.1/wave m z,
      Real.sin z.2.2/wave m z) := by
  constructor
  · intro h
    have f := h (1,0,0)
    have g := h (0,1,0)
    have k := h (0,0,1)
    simp [first,slope,sine,dot3,sub_eq_zero] at f g k
    exact Prod.ext f.symm (Prod.ext g.symm k.symm)
  · rintro rfl u
    simp only [first,slope,sine,dot3]
    ring

theorem stationary_circle {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z) :
    Real.cos z.1 ^ 2=1-v.1^2*latticeEnergy m z ∧
    Real.cos z.2.1 ^ 2=1-v.2.1^2*latticeEnergy m z ∧
    Real.cos z.2.2 ^ 2=1-v.2.2^2*latticeEnergy m z := by
  rw [(stationary_iff _ _ _).mp hs,←wave_sq hm]
  have hn := (wave_pos hm z).ne'
  have h (x : ℝ) : Real.cos x ^ 2=1-(Real.sin x / wave m z)^2*wave m z^2 := by
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    linarith only [Real.sin_sq_add_cos_sq x]
  exact ⟨h _,h _,h _⟩

def cubic (z u : RealTriple) :=
  -(Real.sin z.1*u.1^3+Real.sin z.2.1*u.2.1^3+Real.sin z.2.2*u.2.2^3)

variable {m r : ℝ} {z u a : ℝ → RealTriple}

theorem first_along (hm : 0<m) (hz : Along z (u r) r) (hu : Along u (a r) r)
    (v : RealTriple) :
    HasDerivAt (fun s => first m v (z s) (u s))
      (second m (z r) (u r) (u r)+first m v (z r) (a r)) r := by
  apply ((slope_along hm hz hu).sub (dot_along hu v)).congr_deriv
  unfold first
  ring

theorem bend_at_corner (hz : Along z (u r) r) {d : RealTriple} (hu : Along u d r)
    (hc : Corner (z r)) :
    HasDerivAt (fun s => bend (z s) (u s) (u s)) (cubic (z r) (u r)) r := by
  apply ((((hz.1.cos.mul hu.1).mul hu.1).add ((hz.2.1.cos.mul hu.2.1).mul hu.2.1)).add
    ((hz.2.2.cos.mul hu.2.2).mul hu.2.2)).congr_deriv
  simp only [Pi.mul_apply,hc.1,hc.2.1,hc.2.2,cubic]
  ring

theorem second_at_corner (hm : 0<m) (hz : Along z (u r) r) {d : RealTriple}
    (hu : Along u d r) (hc : Corner (z r)) (hk : dot3 (sine (z r)) (u r)=0) :
    HasDerivAt (fun s => second m (z s) (u s) (u s))
      (cubic (z r) (u r)/wave m (z r)) r := by
  have hn := (wave_pos hm (z r)).ne'
  have h := slope_along hm hz hu
  apply (((bend_at_corner hz hu hc).sub (h.mul h)).div (wave_along hm hz) hn).congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply,bend,hc.1,hc.2.1,hc.2.2,slope,hk,zero_div,
    zero_mul,mul_zero,zero_add,sub_zero]
  field_simp

/-- The path may bend in the eliminated coordinate. At the stationary
corner, only its tangent enters the third derivative on the Hessian kernel. -/
theorem stationary_curve_jet (hm : 0<m) (hz : ∀ᶠ s in 𝓝 r, Along z (u s) s)
    (hu : ∀ᶠ s in 𝓝 r, Along u (a s) s) {b : RealTriple} (ha : Along a b r)
    {v : RealTriple} (hs : Stationary m v (z r)) (hc : Corner (z r))
    (hk : dot3 (sine (z r)) (u r)=0) :
    let f := fun s => phase m v (z s)
    deriv f r=0 ∧ deriv (deriv f) r=0 ∧
      HasDerivAt (deriv (deriv f)) (cubic (z r) (u r)/wave m (z r)) r := by
  dsimp only
  have e : deriv (fun s => phase m v (z s)) =ᶠ[𝓝 r] fun s => first m v (z s) (u s) :=
    hz.mono fun _ h => (phase_along hm h v).deriv
  have g : deriv (fun s => first m v (z s) (u s)) =ᶠ[𝓝 r]
      fun s => second m (z s) (u s) (u s)+first m v (z s) (a s) :=
    (hz.and hu).mono fun _ h => (first_along hm h.1 h.2 v).deriv
  have ker := (corner_kernel hm hc _).mpr hk
  have eg := e.deriv.trans g
  refine ⟨e.eq_of_nhds.trans (hs _),eg.eq_of_nhds.trans ?_,?_⟩
  · exact (congrArg₂ (· + ·) (ker _) (hs _)).trans (add_zero 0)
  apply HasDerivAt.congr_of_eventuallyEq _ eg
  have l := ((slope_along hm hz.self_of_nhds ha).sub (dot_along ha v))
  have le : HasDerivAt (fun s => first m v (z s) (a s)) 0 r := by
    apply l.congr_deriv
    rw [ker,zero_add]
    exact hs b
  simpa only [add_zero] using (second_at_corner hm hz.self_of_nhds hu.self_of_nhds hc hk).add le

end Dispersion

end
end SlabHeat3D
