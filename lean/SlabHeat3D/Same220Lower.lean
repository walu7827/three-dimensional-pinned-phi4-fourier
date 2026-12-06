import SlabHeat3D.Same220Multi
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable (ez : Tendsto ε atTop (𝓝 0)) (k : ℕ) {D t : ℝ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Xₙ" => fun n => ComplexSlots (Jₙ n) (k+3)
local notation "Tₙ" => fun n => symmetricTensors (Jₙ n) (k+3)
local notation "Gₙ" => fun n => gibbs n (m n) ν 1 (ε n)

theorem lower_same220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x : Xₙ n,separated220 (W n s) D x →
      ∀ y,y=x ∨ y=harmonicAction (W n s) x →
        (∑ j : Fin (k+3),layerSize (act194 (energyAppellGram (W n s) (Gₙ n) (k:=j.val)) y))≤
          ε n*t := by
  let L := k+3
  obtain ⟨u,up,pay⟩ := tune220 ((L:ℝ)^2) tp
  filter_upwards [eventually_all.mpr (fun j : Fin L =>
    multi_same220 (m:=m) p a k dp j.val false up)] with n h
  intro s x hx y hy
  calc
    _ ≤ ∑ _j : Fin L,(L:ℝ)*(ε n*u) := by
      apply sum_le_sum
      intro j _
      have b := h j s x hx
      simp only [lower_action194 _ _ _ j.isLt,power194,Bool.false_eq_true,if_false] at b
      rcases hy with rfl|rfl
      · exact (b 0).1.trans (le_mul_of_one_le_left (mul_nonneg (a n) up.le)
          (by exact_mod_cast (show 1≤L by unfold L;omega)))
      · refine (harmonic_column194 p (a n) s _ _).trans
          ((sum_le_sum (fun i _ => (b i).2)).trans_eq ?_)
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left pay (a n))

include ez in
/-- The low-degree projection on the input and the Schur correction
on its harmonic image, for the very Gram used in (175). -/
theorem projection_same220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x : Xₙ n,separated220 (W n s) D x →
      projection194 p (a n) s x (ε n*t) ∧
      ∀ o E q,DiagonalGradeEstimate (k:=k+2) (W n s) ν 1 (ε n) (radius195 ν 1 k) o E q →
        ∀ y : Tₙ n,y.val=harmonicAction (W n s) x →
        layerSize ((E y).val-act194 (normalizedGram (W n s) (Gₙ n)) y.val)≤ε n^2*t := by
  let L := k+2
  let R := Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((L+1:ℕ):ℝ)+1)^2)
  have rp : 0<R := Real.exp_pos _
  obtain ⟨u,up,pay⟩ := tune220 (1+2*R) tp
  filter_upwards [tiny220 ez (Real.exp (max 0 (degreeExponent ν 1)*((L:ℝ)+1)^4)),
    lower_same220 (m:=m) p a k dp tp,lower_same220 (m:=m) p a k dp up] with n sm b c
  intro s x hx
  obtain ⟨T,right,_,bound⟩ := principal_gram_inverse (n:=n) (M:=m n)
    p zero_le_one (a n) s (le_refl L) le_rfl sm
  refine ⟨project194 p (a n) s sm T right bound x
    (columns194 p (a n) s x (b s x hx x (Or.inl rfl))).2,?_⟩
  intro o E q diag y hy
  rw [diagonal_identify194 p (a n) s T right diag]
  refine (correction194 p (a n) s T bound y.val (mul_nonneg (a n) up.le)
    (columns194 p (a n) s y.val (c s x hx y.val (Or.inr hy))).1).trans ?_
  change 2*R*ε n*(ε n*u)≤_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (show 2*R*u≤t by linarith only [pay,up]) (sq_nonneg _))

include ez in
theorem slice_projection_same220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x : Xₙ n,separated220 (W n s) D x →
      (∑ i,∫ z,‖lowSlice194 p (a n) s x i z‖^2 ∂(Gₙ n))/slabVolume n (m n)≤
        8*(ε n*t)^2 := by
  obtain ⟨u,up,pay⟩ := tune220 ((k+2:ℕ):ℝ) tp
  filter_upwards [tiny220 ez (Real.exp (max 0 (degreeExponent ν 1)*(((k+1:ℕ):ℝ)+1)^4)),
    eventually_all.mpr (fun j : Fin (k+2) => slices_same220 (m:=m) p a k dp j.val false up)]
    with n sm h
  intro s x hx
  refine (slice_project194 p (a n) s sm x (r:=ε n*t) ?_).2
  refine (sum_le_sum (g:=fun _ => ε n*u) (fun j _ => ?_)).trans ?_
  · simpa only [lower_action194 _ _ _ j.isLt,power194,Bool.false_eq_true,if_false] using h j s x hx
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left pay (a n)

end
end SlabHeat3D.EulerSum
