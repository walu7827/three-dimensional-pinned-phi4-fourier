import SlabHeat3D.Tail200Gap
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}

include scale hd aspect in
theorem eventual_linear_gap200 (hb : 0<B) (q : ℕ) :
    ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,LinearGap200 (n:=n) (M:=m n) p (a n) s B q := by
  obtain ⟨H,_,size⟩ := board190_scale a scale
  obtain ⟨E,c,ep,_,_,control⟩ := uniform_layer_control p (show 0≤B+1 by linarith) hd
  let C := max (fullGradeExponent ν 1) (2*gradeExponent ν 1)
  have cp : 0≤C := by
    apply le_trans _ (le_max_right _ _)
    unfold gradeExponent
    linarith [le_max_left (0:ℝ) (degreeExponent ν 1)]
  filter_upwards [eventually_gt_atTop 0,aspect,size,growing_coupling_small ep H,
    growing_degree_small (H:=H) cp,growing_schedule hb,
    window_count_top.eventually (eventually_ge_atTop q)] with n hn ar t small degree sched le
  intro s
  exact linear_gap200 p (a n) s B hn hb (control n (m n) ar _ (a n) (small _ t) s)
    (sched _ (memLp_const (1:ℂ)))
    (show SourceDegreeBudget ν 1 (ε n) C (windowCount n+1) from
      ⟨le_max_left _ _,le_max_right _ _,degree _ (a n) t⟩) le

end
end SlabHeat3D.EulerSum
