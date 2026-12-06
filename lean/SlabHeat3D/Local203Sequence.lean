import SlabHeat3D.Local203Read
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

local notation "R₀" => fun n => growingWindows B n

variable (hl : 0<ℓ)

include scale hd aspect hg hl in
/-- The replacement on the original summed input, before applying O.
The same threshold works for every frequency. For each fixed frequency
the normalized error tends to zero, with integrable domination. -/
theorem layer_error203 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ (e : ℕ → ℝ → ℝ) (b : ℝ → ℝ),Integrable b ∧
      (∀ η,Tendsto (fun n => e n η) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η,
        layerSize (((Real.sqrt n:ℂ)⁻¹)^(j+1) •
          gap203 p (a n) s B η (x₀ n s β l η) j)≤e n η ∧ e n η≤b η := by
  have hb := d.trans_le hB
  obtain ⟨w,iw,wp,_,_,u⟩ := r23_201_total p a scale hd aspect g hg ha d hB β l j
  obtain ⟨C,cp,i,v⟩ := r22_kernel_decay (B:=B) p a scale hd aspect (by linarith)
  let f := fun t : ℝ => C*(1+t)^(-((7:ℝ)/6))
  have q (t : ℝ) (ht : 0<t) : 0≤f t := by unfold f; positivity
  let N := ((layerPred j+3:ℕ):ℝ)
  let c := (∫ t in Ioi (0:ℝ),f t)*2
  refine ⟨fun n η => N*w η*(ε n*staticCost203 ν+6*tail203 f n (R₀ n (j+1)) η),
    fun η => N*w η*(staticCost203 ν+6*c), (iw.const_mul _).mul_const _,?_,?_⟩
  · intro η
    have h := (((coupling198 a scale).mul_const (staticCost203 ν)).add
      ((tail_limit203 i q B η j).const_mul 6)).const_mul (N*w η)
    simpa only [zero_mul,mul_zero,add_zero] using h
  filter_upwards [u,v,positive152 a scale hl,fourth_boards p a scale,
    (coupling198 a scale).eventually_le_const zero_lt_one] with n y z hp hn he
  obtain ⟨s,t⟩ := y
  obtain ⟨_,_,r⟩ := z
  refine ⟨s,fun η => ⟨gap_bound203 p (a n) s hn.2 hb hp η _ j (t η).2 i q r,?_⟩⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left (static_pos203 ν) he)
    (mul_le_mul_of_nonneg_left (tail_bound203 i q _ _ _).2 (by norm_num)))
    (mul_nonneg (Nat.cast_nonneg _) (wp η))

end
end SlabHeat3D.EulerSum
