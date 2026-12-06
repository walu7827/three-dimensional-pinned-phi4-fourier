import SlabHeat3D.Join199Scale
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

include a scale in
theorem small199 (k : ℕ) :
    ∀ᶠ n in atTop,∀ i ∈ ({k,k+2} : Finset ℕ),
      ε n*Real.exp (fullGradeExponent ν 1*(((i+1:ℕ):ℝ)+1)^4)≤1/10 := by
  apply (eventually_all_finset _).mpr
  intro i _
  apply ((coupling198 a scale).mul_const _).eventually_le_const
  rw [zero_mul]
  norm_num

include scale hd aspect hg in
/-- Both o(ε²) errors of (194) and (195) after pairing, with all powers
of n and ε from (199). No division by ε or frequency-dependent board. -/
theorem second_bound199 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (i : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ ∀ t : ℝ,0<t →
      ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η,
        ‖weightedGap199 p (a n) s B η i (x₀ n s β l η)‖≤t*b η := by
  let k := layerPred (i+1)
  obtain ⟨b,ib,bp,hb⟩ := physical_diagonal194 p a scale hd aspect g hg ha d hB β l (i+1)
  obtain ⟨z,c,ic,cp,hc⟩ := r22_195 p a scale hd aspect g hg ha d hB β l (i+1)
  obtain ⟨H,_,u⟩ := board190_scale a scale
  let C := readCost196 B (k+3)
  let D₁ := readCost196 B (k+1)
  have cp₁ : 0≤C := by unfold C readCost196; positivity
  have dp : 0≤D₁ := by unfold D₁ readCost196; positivity
  refine ⟨fun η => H^(i+2)*(C*b η+D₁*c η),
    ((ib.const_mul C).add (ic.const_mul D₁)).const_mul _,?_⟩
  intro t ht
  filter_upwards [hb t ht,hc,z.eventually_le_const ht,u,small199 (ν:=ν) a scale k,
    eventually_gt_atTop 0] with n h v r q sm hn
  obtain ⟨s,A,E,Q,diag,e⟩ := h
  obtain ⟨s',w⟩ := v
  intro _ η
  obtain ⟨Y,desc,f⟩ := w η
  have h₀ := gap_bound199 p (a n) s B hn (d.le.trans hB) η sm diag desc
  have hi := mul_le_mul_of_nonneg_left (e η) cp₁
  have lo := mul_le_mul_of_nonneg_left
    (f.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r (cp η))
      (sq_nonneg _))) dp
  have bound := (h₀.trans (add_le_add hi lo)).trans_eq
    (show C*(ε n^2*(t*b η))+D₁*(ε n^2*(t*c η))=
      ε n^2*(t*(C*b η+D₁*c η)) by ring)
  apply (weighted_bound199 p (a n) s B hn η i (x₀ n s β l η) bound).trans
  rw [mul_left_comm t]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (a n) (Real.sqrt_nonneg _)) q _) (mul_nonneg ht.le
      (add_nonneg (mul_nonneg cp₁ (bp η)) (mul_nonneg dp (cp η))))

end
end SlabHeat3D.EulerSum
