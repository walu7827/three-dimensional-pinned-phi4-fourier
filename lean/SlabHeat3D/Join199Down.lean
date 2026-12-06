import SlabHeat3D.Join199Limit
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
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)

include scale hd aspect hg in
theorem down_limit199 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0<j) :
    Dominated199 (fun n η => if s : 3*ε n<ν^4 then
      downGap199 p (a n) s B η (x₀ n s β l η) j else 0) := by
  let k := layerPred j
  let e := fun n η => if s : 3*ε n<ν^4 then
    layerSize (tripleGap199 p (a n) s B η (x₀ n s β l η) j)/(Real.sqrt n)^j else 0
  let f := fun n η => if s : 3*ε n<ν^4 then
    downGap199 p (a n) s B η (x₀ n s β l η) j else 0
  obtain ⟨H,hp,u⟩ := board190_scale a scale
  let C := H^j*readCost196 B (k+1)
  have cp : 0≤C := by
    have := zero_le_one.trans hp
    unfold C readCost196
    positivity
  have bound : ∀ᶠ n in atTop,∀ η,‖f n η‖≤C*e n η := by
    filter_upwards [fourth_boards p a scale,small199 (ν:=ν) a scale k,u] with n q sm hn₀
    obtain ⟨s,hn⟩ := q
    intro η
    let y := tripleGap199 p (a n) s B η (x₀ n s β l η) j
    have sn : 0<Real.sqrt n := Real.sqrt_pos_of_pos (by positivity)
    have pos : 0≤readCost196 B (k+1) := by unfold readCost196; positivity
    have w := read_bound199 p (a n) s hn (d.le.trans hB) η (sm k (by simp)) y
    simp only [f,e,dif_pos s,downGap199,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (a n)]
    apply (mul_le_mul_of_nonneg_left w (pow_nonneg (a n) j)).trans
    rw [←mul_div_assoc,le_div_iff₀ (pow_pos sn _)]
    have v := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (a n) sn.le) hn₀ j)
      (mul_nonneg pos (layer_size_nonneg y))
    rw [mul_pow] at v
    unfold C
    exact le_trans (le_of_eq (by ring : ε n^j*(readCost196 B (k+1)*layerSize y)*(Real.sqrt n)^j=
      ε n^j*(Real.sqrt n)^j*(readCost196 B (k+1)*layerSize y))) (v.trans_eq (mul_assoc _ _ _).symm)
  constructor
  · intro η
    have z : Tendsto (fun n => e n η) atTop (𝓝 0) :=
      r22_197 p a scale hd aspect g hg ha d hB β l j η hj
    have t := z.const_mul C
    rw [mul_zero] at t
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (bound.mono fun _ h => h η) t)
  obtain ⟨b,ib,v⟩ := triple_dom199 p a scale hd aspect g hg ha d hB β l j hj
  refine ⟨fun η => C*b η,ib.const_mul C,?_⟩
  filter_upwards [bound,v,fourth_boards p a scale] with n h r q
  intro η
  apply (h η).trans
  apply mul_le_mul_of_nonneg_left _ cp
  simpa only [e,dif_pos q.1] using r q.1 η

end
end SlabHeat3D.EulerSum
