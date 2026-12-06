import SlabHeat3D.Layer191Envelope
import SlabHeat3D.Layer191Normalize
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
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

private theorem seed191 {n M : ℕ} [NeZero M]
    {X : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ} {c : ℝ}
    (hc : 0≤c) (h : PairBound X c) :
    layerSize (halfSlots X)≤Real.sqrt 2*(c/2) := by
  have u := input_pair_scale h (1/2)
  rw [show ‖(1/2:ℂ)‖*c=c/2 by norm_num; ring] at u
  exact quadratic_matrix_size _ (by positivity) (input_row_mass (by positivity) u)

include scale hd aspect hg in
/-- R22 §1, size bounds in (191) with the frequency domination used
in §6. For each fixed positive layer j+1 a single integrable function
bounds both tensors for every labelled choice on the true input. -/
theorem r22_191_size (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      ∀ η : ℝ,∀ t : Path191 (j+1),
        let x := halfSlots (F n (W n s) β l η)
        layerSize (u191 (W n s) B (η/n) x j t)+
          layerSize (v191 (W n s) B (η/n) x (j+1) t)≤b η := by
  have hb := d.trans_le hB
  obtain ⟨E,C,ep,_,cp,decay⟩ := slab_position_decay p (show 0≤B+1 by linarith) hd
  obtain ⟨H,_,size⟩ := board190_scale a scale
  obtain ⟨w,i,wp,bound⟩ := envelope191 (m:=m) p a scale g hg ha d hB β l
  let K := threeCost ν C*Real.sqrt (B+1)
  let D₁ := Real.sqrt ((1/ν^2)^3)
  have kp : 0≤K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have dp : 0≤D₁ := Real.sqrt_nonneg _
  refine ⟨fun η => (D₁*K^j+K^(j+1))*(Real.sqrt 2*(w η/2)),
    ((i.div_const 2).const_mul _).const_mul _,?_⟩
  filter_upwards [size,aspect,bound,growing_coupling_small ep H,eventually_gt_atTop 0]
    with n z ar h small hn
  intro s η t
  let x := halfSlots (F n (W n s) β l η)
  let u : Path191 j × Fin (layerPred j+1) := t
  have v := v191_bound p (a n) s hn hb cp.le
    (fun r hr => decay n (m n) ar _ (a n) (small _ z) s r hr.1 hr.2) (η/n) x
  have y := (rise191_size p (a n) s (v191 (W n s) B (η/n) x j u.1) u.2).trans
    (mul_le_mul_of_nonneg_left (v j u.1) dp)
  refine (add_le_add y (v (j+1) t)).trans ?_
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_left (seed191 (wp η) (h s η))
    (show 0≤D₁*K^j+K^(j+1) by positivity)

end
end SlabHeat3D.EulerSum
