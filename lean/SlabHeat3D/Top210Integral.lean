import SlabHeat3D.Top210Board
import SlabHeat3D.Top210Fixed
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

variable {α δ : ℝ}

variable (hl : 0<ℓ)
local notation "T₀" => top210 (m:=m) p a g α δ B

include scale hd aspect hg hl in
/-- The two omitted terms at l=i+2, with the original frequency envelope.
Choose i first and then the board threshold. -/
theorem top_small210 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) {r : ℝ} (hr : 0<r) :
    ∀ᶠ i in atTop,∀ᶠ n in atTop,Integrable (T₀ β l i n) ∧
      ‖∫ η,T₀ β l i n η‖<r := by
  obtain ⟨u,t,h⟩ := board_bound210 p a scale hd aspect hl (d.trans_le hB)
  obtain ⟨b,ib,bp,w⟩ := envelope191 (m:=m) p a scale g hg ha d hB β l
  let f := fun η => Real.sqrt 2*(b η/2)
  have fi : Integrable f := (ib.div_const 2).const_mul _
  have q := t.mul_const (∫ η,f η)
  rw [zero_mul] at q
  filter_upwards [q.eventually_lt_const hr] with i small
  filter_upwards [fourth_boards p a scale,w,(h i).2] with n y v z
  obtain ⟨s,hn⟩ := y
  have j : Integrable (T₀ β l i n) := by
    change Integrable (fun η => T₀ β l i n η)
    simp only [top210,dif_pos s]
    exact omitted_integrable210 p (a n) s B hn (d.le.trans hB) _
      (input199 p a g hl ha d hB β inv l s hn) i
  refine ⟨j,(norm_integral_le_integral_norm _).trans_lt
    ((integral_mono j.norm (fi.const_mul (u i)) ?_).trans_lt ?_)⟩
  · intro η
    change ‖T₀ β l i n η‖≤u i*f η
    simp only [top210,dif_pos s]
    exact (z s η _).trans (mul_le_mul_of_nonneg_left (pair_size201 (bp η) (v s η)) (h i).1)
  · rw [integral_const_mul]
    exact small

end
end SlabHeat3D.EulerSum
