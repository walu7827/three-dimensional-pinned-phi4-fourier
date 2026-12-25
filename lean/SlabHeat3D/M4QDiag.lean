import SlabHeat3D.M4QMulti
import SlabHeat3D.Same220Diagonal

/-!
# M4: the second-order diagonal estimate with explicit errors (R22 `diagonal_same220` at one slab)

graded.tex le:second-order, first identity: on separated inputs
`(L_{jj}-C_j)V = εP_jV + ε²M_jV + o(ε²)`. The Lean realization `diagonal_same220` (fixed degree)
assembles `close_diagonal194` from `weak194` + `small_cross194` (cross Gram blocks to lower degree),
`return_bound194` + `shift_error194` (the single two-point correction `ε²D_*`) and
`diag.near` (inverse Gram on the selected drift), with every input made small by eventual
statements. Here the same assembly is done at one slab and any degree `k+3`, with the inputs as
explicit numbers (`diag_combine`): each is supplied by the quantitative lemmas
`projection_q`, `slice_projection_q`, `slices_q`, `multi_q`, `selected_q`.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "F" => driftCost ν 1

include p a s in
/-- **The second-order diagonal estimate with explicit inputs.** -/
theorem diag_combine {k : ℕ} {ρ : ℝ} {o : symmetricTensors J (k+3) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors J (k+3) ≃ₗ[ℂ] symmetricTensors J (k+3)}
    {q : symmetricTensors J (k+3) →ₗ[ℂ] symmetricTensors J (k+3)}
    (diag : DiagonalGradeEstimate (k:=k+2) U ν 1 ε ρ o E q) (ρp : 0 ≤ ρ)
    (sm : ε*Real.exp (2*gradeExponent ν 1*((((k+1+1+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm2 : forceGapCost ν*ε^2 ≤ 1)
    (x : symmetricTensors J (k+3)) {b c σ μ κ ζ : ℝ} (bp : 0 ≤ b) (cp : 0 ≤ c) (σp : 0 ≤ σ)
    (proj : projection194 p a s x.val (ε*b))
    (slice : (∑ i,∫ z,‖lowSlice194 p a s x.val i z‖^2 ∂γ)/slabVolume n M ≤ 8*(ε*c)^2)
    (stk : stack194 (fun i => layerSize (multi194 p a s (k+2) true (headSlices x.val i))) ≤ ε^2*σ)
    (mlt : ∀ h,layerSize (multi194 p a s (k+3) true (driftLeg U h x.val)) ≤ ε^2*μ)
    (corr : ∀ y : symmetricTensors J (k+3),y.val=harmonicAction U x.val →
      layerSize ((E y).val-act194 (normalizedGram U γ) y.val) ≤ ε^2*κ)
    (sel : layerSize (selectedDrift U U⁻¹ x.val) ≤ ζ) :
    layerSize ((q x).val-harmonicAction U x.val-(3*(ε:ℂ)) • selectedDrift U U⁻¹ x.val-
        (ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
      2*(ε^2*(crossCost194 ν (k+1)*(b+c)+((k+3:ℕ):ℝ)^2*F*σ)+
        (((k+3:ℕ):ℝ)*(3^(k+2)*(forceGapCost ν*ε^2)^2*(F*layerSize x.val))+
          ((k+3:ℕ):ℝ)*(ε^2*μ)+ε^2*κ+3*ε*(ε*ρ*ζ)+
          ε^2*(ε*ρ*(((k+2+1:ℕ):ℝ)*forceGapCost ν*F*layerSize x.val)))) := by
  have Fp : 0 ≤ F := zero_le_one.trans (drift_cost_one zero_le_one)
  let y : symmetricTensors J (k+3) := ⟨harmonicAction U x.val,harmonic_action_symmetric U x.property⟩
  let z : symmetricTensors J (k+3) := ⟨selectedDrift U U⁻¹ x.val,selected_drift_symmetric U U⁻¹ x.property⟩
  have w : ∀ H : symmetricTensors J (k+3),
      ‖∑ i,conj (H.val i)*((E (q x)).val-front194 p a s x.val) i‖/slabVolume n M ≤
        (ε^2*(crossCost194 ν (k+1)*(b+c)+((k+3:ℕ):ℝ)^2*F*σ))*layerSize H.val := by
    intro H
    have h := small_cross194 (L:=k+1) p a s sm H.property x.property bp cp proj slice
    refine (weak194 p a s diag H x).trans ((add_le_add h (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left stk (by positivity)) (layer_size_nonneg _))).trans (le_of_eq ?_))
    push_cast; ring
  have wp : 0 ≤ ε^2*(crossCost194 ν (k+1)*(b+c)+((k+3:ℕ):ℝ)^2*F*σ) := by
    have := cross_cost_pos194 ν (k+1)
    positivity
  have vp : 0 ≤ Real.sqrt (slabVolume n M) := Real.sqrt_nonneg _
  have shift : layerSize ((∑ h,slicedPair194 U γ h x.val)-pairAction194 U γ (harmonicAction U x.val)-
      (ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
        ((k+3:ℕ):ℝ)*(3^(k+2)*(forceGapCost ν*ε^2)^2*(F*layerSize x.val)) := by
    have t := div_le_div_of_nonneg_right (shift_error194 (k:=k+2) p a s sm2 x.property) vp
    refine t.trans (le_of_eq ?_)
    unfold layerSize; ring
  have mass : layerSize ((∑ h,slicedPair194 U γ h x.val)+((-3:ℂ)*ε) • allPairs U⁻¹ y.val-
      (E y).val-(ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
        ((k+3:ℕ):ℝ)*(3^(k+2)*(forceGapCost ν*ε^2)^2*(F*layerSize x.val))+
          ((k+3:ℕ):ℝ)*(ε^2*μ)+ε^2*κ := by
    refine (return_bound194 (L:=k+2) p a s x.val x.property (E y).val).trans ?_
    refine add_le_add (add_le_add shift ?_) (corr y rfl)
    refine (sum_le_sum fun h _ => mlt h).trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have prod : layerSize ((3*(ε:ℂ)) • ((E z).val-z.val)) ≤ 3*ε*(ε*ρ*ζ) := by
    rw [smul_layer_size,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
    have nr := div_le_div_of_nonneg_right (diag.near z) vp
    rw [mul_div_assoc] at nr
    exact mul_le_mul_of_nonneg_left (nr.trans (mul_le_mul_of_nonneg_left sel (by positivity)))
      (by positivity)
  refine (close_diagonal194 p a s diag ρp x y z rfl rfl wp w).trans ?_
  gcongr


theorem mB_eps (ν ε : ℝ) (j l rb : ℕ) (T X : ℝ) : mB ν ε j l rb T X=ε*mB ν 1 j l rb T X := by
  unfold mB; ring

theorem sB_eps (ν ε : ℝ) (j l rb : ℕ) (T X : ℝ) : sB' ν ε j l rb T X=ε*sB' ν 1 j l rb T X := by
  unfold sB'; ring

theorem mB_nonneg (hν : 0<ν) (j l rb : ℕ) {T X : ℝ} (hT : 0 ≤ T) (hX : 0 ≤ X) : 0 ≤ mB ν 1 j l rb T X := by
  have := cost_pos194 (k:=j) (l:=l+1) hν
  have := zero_le_one.trans (forward_cost_one (ν:=ν) (g:=1) zero_le_one)
  unfold mB; positivity

theorem sB_nonneg (hν : 0<ν) (j l rb : ℕ) {T X : ℝ} (hT : 0 ≤ T) (hX : 0 ≤ X) : 0 ≤ sB' ν 1 j l rb T X := by
  have := cost_pos194 (k:=j) (l:=l) hν
  have := zero_le_one.trans (forward_cost_one (ν:=ν) (g:=1) zero_le_one)
  unfold sB'; positivity

include p a s in
/-- **The second-order diagonal estimate from row approximations and physical readings**
(`diag_combine` with every input supplied by the quantitative lemmas). -/
theorem diag_q {k : ℕ} {ρ : ℝ} {o : symmetricTensors J (k+3) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors J (k+3) ≃ₗ[ℂ] symmetricTensors J (k+3)}
    {q : symmetricTensors J (k+3) →ₗ[ℂ] symmetricTensors J (k+3)}
    (diag : DiagonalGradeEstimate (k:=k+2) U ν 1 ε ρ o E q) (ρp : 0 ≤ ρ)
    (sm : ε*Real.exp (2*gradeExponent ν 1*((((k+1+1+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm2 : forceGapCost ν*ε^2 ≤ 1)
    (sm3 : ε*Real.exp (max 0 (degreeExponent ν 1)*(((k+2:ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm4 : ε*Real.exp (max 0 (degreeExponent ν 1)*(((k+1:ℕ):ℝ)+1)^4) ≤ 1/10)
    (x : symmetricTensors J (k+3)) (rb : ℕ) {r : ℕ} {c δ β CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hi : RowQ U (shortChart U⁻¹) r c δ) (hil : RowQ U (shortChart U⁻¹*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (βp : 0 ≤ β) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ {d : ℕ} (e : MarkLayout (k+3) d) (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x.val) ≤ β) :
    let T := tq r c δ β (cLength x.val)/Real.sqrt (slabVolume n M)
    let X := layerSize x.val
    let C := forwardCost ν 1
    layerSize ((q x).val-harmonicAction U x.val-(3*(ε:ℂ)) • selectedDrift U U⁻¹ x.val-
        (ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
      2*(ε^2*(crossCost194 ν (k+1)*((∑ j : Fin (k+3),mB ν 1 j (k+2) rb T X)+
            ∑ j : Fin (k+2),sB' ν 1 j (k+2) rb T X)+
          ((k+3:ℕ):ℝ)^2*F*(cost194 ν (k+2) (k+2)*(Real.sqrt (count194 rb)*(C^(k+2-2)*T)+
            Real.exp (-rate194 ν (k+2+(k+2))*rb)*(C^(k+2)*X))))+
        (((k+3:ℕ):ℝ)*(3^(k+2)*(forceGapCost ν*ε^2)^2*(F*X))+
          ((k+3:ℕ):ℝ)*(ε^2*(cost194 ν (k+3) (k+2+1)*(Real.sqrt (count194 rb)*(C^(k+2+1-2)*(CL*T))+
            Real.exp (-rate194 ν (k+3+(k+2+1))*rb)*(C^(k+2+1)*(CL*X)))))+
          ε^2*(2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2)*
            ∑ j : Fin (k+3),((k+2:ℕ)+1)*(CL*mB ν 1 j (k+2) rb T X))+
          3*ε*(ε*ρ*((k+3:ℕ)^2*((1+1/ν)^2*(2*(CL*tq r c δ β (cLength x.val)/
            Real.sqrt (slabVolume n M))))))+
          ε^2*(ε*ρ*(((k+2+1:ℕ):ℝ)*forceGapCost ν*F*X)))) := by
  intro T X C
  have vp : 0 ≤ Real.sqrt (slabVolume n M) := Real.sqrt_nonneg _
  have Tn : 0 ≤ T := div_nonneg (tq_nonneg βp hc hδ (coeff_nonneg _)) vp
  have Xn : 0 ≤ X := layer_size_nonneg _
  obtain ⟨proj,cor⟩ := projection_q p a s rb (l:=k+2) sm3 x.val ha hal hL h1 βp hc hδ (fun e => read e)
  have sl := slice_projection_q p a s rb (L:=k+1) sm4 x.val ha hal hL h1 βp hc hδ (fun e => read e)
  have es : (∑ j : Fin (k+1+1),sB' ν ε j (k+1+1) rb T X)=ε*∑ j : Fin (k+1+1),sB' ν 1 j (k+1+1) rb T X := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => sB_eps _ _ _ _ _ _ _
  have em : (∑ j : Fin (k+2+1),mB ν ε j (k+2) rb T X)=ε*∑ j : Fin (k+2+1),mB ν 1 j (k+2) rb T X := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => mB_eps _ _ _ _ _ _ _
  have sl' : (∑ i,∫ z,‖lowSlice194 p a s x.val i z‖^2 ∂γ)/slabVolume n M ≤
      8*(ε*∑ j : Fin (k+1+1),sB' ν 1 j (k+1+1) rb T X)^2 := by rw [← es]; exact sl
  have proj' : projection194 p a s x.val (ε*∑ j : Fin (k+2+1),mB ν 1 j (k+2) rb T X) := by
    rw [← em]; exact proj
  refine diag_combine p a s diag ρp sm sm2 x (sum_nonneg fun j _ => mB_nonneg p _ _ _ Tn Xn)
    (sum_nonneg fun j _ => sB_nonneg p _ _ _ Tn Xn) ?_ proj' sl' ?_ ?_ ?_ ?_
  · have := cost_pos194 (k:=k+2) (l:=k+2) p
    have := zero_le_one.trans (forward_cost_one (ν:=ν) (g:=1) zero_le_one)
    positivity
  · have st := slices_q p a s (k+2) true rb (l:=k+2) x.val ha hal hL h1 βp hc hδ (fun e => read e)
    simpa only [power194,if_true] using st
  · intro h
    have mt := (multi_q p a s (k+3) true rb (l:=k+2) x.val ha hal hL h1 βp hc hδ (fun e => read e) h).2
    simpa only [power194,if_true] using mt
  · intro y hy
    refine (cor ρ o E q diag y hy).trans (le_of_eq ?_)
    have ec : (∑ j : Fin (k+2+1),((k+2:ℕ)+1:ℝ)*(CL*mB ν ε j (k+2) rb T X))=
        ε*∑ j : Fin (k+2+1),((k+2:ℕ)+1:ℝ)*(CL*mB ν 1 j (k+2) rb T X) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [mB_eps]; ring
    rw [ec]; ring
  · exact selected_q p a s hi hil hL h1 βp hc hδ x.val (fun e => read e)

/-- Cauchy–Schwarz for a real test against real parts. -/
theorem re_pair_le {ι : Type*} [Fintype ι] (h : ι → ℝ) (v : ι → ℂ) :
    |∑ t,h t*(v t).re| ≤ Real.sqrt (∑ t,h t^2)*cLength v := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ h (fun t => (v t).re)
  have hv : ∑ t,(v t).re^2 ≤ cMass v := sum_le_sum fun t _ => by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (v t).im]
  rw [cLength,← Real.sqrt_mul (sum_nonneg fun t _ => sq_nonneg (h t))]
  apply Real.abs_le_sqrt
  exact cs.trans (mul_le_mul_of_nonneg_left hv (sum_nonneg fun t _ => sq_nonneg _))

/-- **The Gram pairing of the diagonal output, to second order.** With `R` the second-order
diagonal approximation `HZ+3εZ_sel+ε²MZ`, the pairing `Σ h·Re E(QZ)` is that of `R` up to
`√Σh²·(1+ερ)·|QZ-R|`; the last factor is the bound of `diag_q` times `√V`. -/
theorem gram_pair_second {k : ℕ} {W : Matrix I I ℝ} {v g' e ρ : ℝ}
    {O : symmetricTensors J (k+1) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors J (k+1) ≃ₗ[ℂ] symmetricTensors J (k+1)}
    {Q : symmetricTensors J (k+1) →ₗ[ℂ] symmetricTensors J (k+1)}
    (diag : DiagonalGradeEstimate W v g' e ρ O E Q) (h : (Fin (k+1) → J) → ℝ)
    (K R : symmetricTensors J (k+1)) :
    |∑ t,h t*((E (Q K)).val t).re-∑ t,h t*((E R).val t).re| ≤
      Real.sqrt (∑ t,h t^2)*((1+e*ρ)*cLength ((Q K).val-R.val)) := by
  rw [← sum_sub_distrib]
  have eq : ∀ t,h t*((E (Q K)).val t).re-h t*((E R).val t).re=h t*((E (Q K-R)).val t).re := by
    intro t; rw [map_sub]; simp [mul_sub]
  simp only [eq]
  refine (re_pair_le h _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have nr := diag.near (Q K-R)
  have tri : cLength (E (Q K-R)).val ≤ cLength ((E (Q K-R)).val-(Q K-R).val)+cLength (Q K-R).val := by
    have := coeff_add ((E (Q K-R)).val-(Q K-R).val) (Q K-R).val
    simpa using this
  have e2 : (Q K-R).val=(Q K).val-R.val := rfl
  rw [e2] at nr tri
  nlinarith [coeff_nonneg ((Q K).val-R.val)]

end
end SlabHeat3D.EulerSum
