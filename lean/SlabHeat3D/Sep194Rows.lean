import SlabHeat3D.Sep194Local
namespace SlabHeat3D.EulerSum
open Finset Matrix MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)

local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

variable {A H : ∀ n : ℕ, 3*ε n<ν^4 →
  Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℝ}

/-- Approximate a prescribed energy row by a finite combination of
physical rows. The bound on the weights is independent of the accuracy. -/
theorem rows194 (ha : Local194 A) :
    ∃ C : ℝ,0≤C ∧ ∀ t : ℝ,0<t → ∃ r : ℕ,∀ᶠ n in atTop,∀ s,∀ b : Bool,
      ∃ L : Matrix (Iₙ n) (Jₙ n) ℝ,near192 id site192 r L ∧ ‖L‖≤C ∧
        ‖pick194 (A n s) b‖≤C ∧ ‖oldRow192 (W n s) L‖≤C ∧
        ‖pick194 (A n s) b-oldRow192 (W n s) L‖≤t := by
  obtain ⟨⟨D,dp,h⟩,f⟩ := product194 ha (chart194 p a)
  obtain ⟨E,ep,g⟩ := ha.1
  let P := 1+1/ν
  have pp : 0<P := by unfold P; positivity
  let C := E+(D+1)+(D+1)*P
  refine ⟨C,by unfold C; positivity,?_⟩
  intro t ht
  let q := min 1 (t/P)
  obtain ⟨r,w⟩ := f q (by unfold q; positivity)
  refine ⟨r,?_⟩
  filter_upwards [h,g,w] with n i j z
  intro s b
  obtain ⟨F,l,e⟩ := z s
  have u : ‖F‖≤D+1 := by
    have y := norm_sub_le (A n s*shortChart (W n s)) (A n s*shortChart (W n s)-F)
    rw [sub_sub_cancel] at y
    exact y.trans (add_le_add (i s) (e.trans (min_le_left _ _)))
  have v := (pick_norm194 F b).trans u
  have t₀ : 0≤(D+1)*P := by positivity
  refine ⟨_,pick_near194 l b,v.trans (by unfold C; linarith),
    (pick_norm194 _ _).trans ((j s).trans (by unfold C; linarith)),?_,?_⟩
  · exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul v (chart_inverse_norm192 p (a n) s)
      (norm_nonneg (shortChart (W n s)⁻¹)) (by positivity)).trans (show (D+1)*P≤C by unfold C; linarith))
  exact (error194 p (a n) s _ _ _).trans ((le_div_iff₀ pp).mp (e.trans (min_le_right _ _)))

end
end SlabHeat3D.EulerSum
