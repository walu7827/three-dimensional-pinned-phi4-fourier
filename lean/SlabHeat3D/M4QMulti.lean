import SlabHeat3D.M4QTransfer
import SlabHeat3D.Same220Multi
import SlabHeat3D.Same220Lower

/-!
# M4: quantitative multi-point crossing blocks (R22 `multi_same220` at one slab)

`multi_same220` chooses the board radius and the reading accuracy by `cutoff194` and the reading by
the qualitative `reads_same220`. Here both are explicit: the readings are the bound of
`reads_q` (radius `r` of the row approximation, error `δ`, physical reading bound `b`), and the board
radius `rb` is free; the result is `board194` with these readings (`multi_q`), for the input and for
its image under the drift on any leg, at any degree `l`. growing.tex le:gr-identities takes
`r,rb ≍ n^{2/10000}`.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => forwardCost ν 1

/-- The drift on one leg enlarges the size by at most `‖C^T‖`. -/
theorem drift_size {l : ℕ} (x : ComplexSlots J (l+1)) (h : Fin (l+1)) {CL : ℝ}
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) :
    layerSize (driftLeg U h x) ≤ CL*layerSize x := by
  have e := coeff_of_square (x:=leg194 (energyDriftMatrix U)ᵀ h x) (y:=x)
    (norm_nonneg _) (leg_mass194 _ h x)
  refine (div_le_div_of_nonneg_right e (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hL (layer_size_nonneg _)

include p a s in
/-- **Quantitative `multi_same220`.** -/
theorem multi_q (j : ℕ) (second : Bool) (rb : ℕ) {l : ℕ} (x : ComplexSlots J (l+1)) {r : ℕ} {c δ b CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (bp : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ e : MarkLayout (l+1) (l+1-2),∀ (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x) ≤ b) (h : Fin (l+1)) :
    let T := tq r c δ b (cLength x)/Real.sqrt (slabVolume n M)
    layerSize (multi194 p a s j second x) ≤
        power194 second ε*(cost194 ν j (l+1)*(Real.sqrt (count194 rb)*(C^(l+1-2)*T)+
          Real.exp (-rate194 ν (j+(l+1))*rb)*(C^(l+1)*layerSize x))) ∧
      layerSize (multi194 p a s j second (driftLeg U h x)) ≤
        power194 second ε*(cost194 ν j (l+1)*(Real.sqrt (count194 rb)*(C^(l+1-2)*(CL*T))+
          Real.exp (-rate194 ν (j+(l+1))*rb)*(C^(l+1)*(CL*layerSize x)))) := by
  intro T
  have vp : 0 ≤ Real.sqrt (slabVolume n M) := Real.sqrt_nonneg _
  have tn := tq_nonneg (r:=r) (c:=c) (δ:=δ) (l:=cLength x) bp hc hδ (coeff_nonneg _)
  have Tn : 0 ≤ T := div_nonneg tn vp
  have cp : 0 ≤ C := (norm_nonneg (shortChart U)).trans (chart_norm192 p a s)
  have r1 : Reads194 U x (l+1-2) T := fun e z i c' =>
    div_le_div_of_nonneg_right (reads_q U ha hal hL h1 bp hc hδ x e (read e) h _ _ i c').1 vp
  have r2 : Reads194 U (driftLeg U h x) (l+1-2) (CL*T) := fun e z i c' => by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (reads_q U ha hal hL h1 bp hc hδ x e (read e) h _ _ i c').2 vp
  refine ⟨board194 p a s j second rb x Tn r1,(board194 p a s j second rb _ (by positivity) r2).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (power_pos194 a second)
  apply mul_le_mul_of_nonneg_left _ (cost_pos194 p)
  gcongr
  exact drift_size p a s x h hL

include p a s in
/-- **Quantitative `slices_same220`**: the differentiated leg kept in the square sum. -/
theorem slices_q (j : ℕ) (second : Bool) (rb : ℕ) {l : ℕ} (x : ComplexSlots J (l+1)) {r : ℕ} {c δ b CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (bp : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ e : MarkLayout (l+1) (l-2+1),∀ (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x) ≤ b) :
    stack194 (fun i => layerSize (multi194 p a s j second (headSlices x i))) ≤
      power194 second ε*(cost194 ν j l*(Real.sqrt (count194 rb)*
        (C^(l-2)*(tq r c δ b (cLength x)/Real.sqrt (slabVolume n M)))+
          Real.exp (-rate194 ν (j+l)*rb)*(C^l*layerSize x))) := by
  have vp : 0 ≤ Real.sqrt (slabVolume n M) := Real.sqrt_nonneg _
  have tn := tq_nonneg (r:=r) (c:=c) (δ:=δ) (l:=cLength x) bp hc hδ (coeff_nonneg _)
  exact slice_board194 p a s j second rb x (div_nonneg tn vp) (fun e z i c' =>
    div_le_div_of_nonneg_right (reads_q U ha hal hL h1 bp hc hδ x e (read e) 0 _ _ i c').1 vp)

/-- The bound of one crossing block of `multi_q`. -/
def mB (ν ε : ℝ) (j l rb : ℕ) (T X : ℝ) : ℝ :=
  ε*(cost194 ν j (l+1)*(Real.sqrt (count194 rb)*(forwardCost ν 1^(l+1-2)*T)+
    Real.exp (-rate194 ν (j+(l+1))*rb)*(forwardCost ν 1^(l+1)*X)))

include p a s in
/-- **Quantitative `lower_same220`**: the lower-degree Gram columns of the input and of its
harmonic image. -/
theorem lower_q (rb : ℕ) {l : ℕ} (x : ComplexSlots J (l+1)) {r : ℕ} {c δ b CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (bp : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ e : MarkLayout (l+1) (l+1-2),∀ (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x) ≤ b) :
    let T := tq r c δ b (cLength x)/Real.sqrt (slabVolume n M)
    (∑ j : Fin (l+1),layerSize (act194 (energyAppellGram U (gibbs n M ν 1 ε) (k:=j.val)) x)) ≤
        ∑ j : Fin (l+1),mB ν ε j l rb T (layerSize x) ∧
      (∑ j : Fin (l+1),layerSize (act194 (energyAppellGram U (gibbs n M ν 1 ε) (k:=j.val))
        (harmonicAction U x))) ≤ ∑ j : Fin (l+1),(l+1)*(CL*mB ν ε j l rb T (layerSize x)) := by
  intro T
  constructor
  · refine sum_le_sum fun j _ => ?_
    have b0 := (multi_q p a s j.val false rb x ha hal hL h1 bp hc hδ read 0).1
    rw [lower_action194 p a s j.isLt] at b0
    simpa only [power194,Bool.false_eq_true,if_false,mB] using b0
  · refine sum_le_sum fun j _ => (harmonic_column194 p a s x j.val).trans ?_
    have e : ∀ h : Fin (l+1),layerSize (act194 (energyAppellGram U (gibbs n M ν 1 ε) (k:=j.val))
        (driftLeg U h x)) ≤ CL*mB ν ε j l rb T (layerSize x) := fun h => by
      have b0 := (multi_q p a s j.val false rb x ha hal hL h1 bp hc hδ read h).2
      rw [lower_action194 p a s j.isLt] at b0
      refine b0.trans (le_of_eq ?_)
      simp only [power194,Bool.false_eq_true,if_false,mB]; ring
    refine (sum_le_sum fun h _ => e h).trans (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring

include p a s in
/-- **Quantitative `projection_same220`**: the low-degree projection of the input and the Schur
correction on its harmonic image, with the explicit column bounds of `lower_q`. -/
theorem projection_q (rb : ℕ) {l : ℕ}
    (sm : ε*Real.exp (max 0 (degreeExponent ν 1)*((l:ℝ)+1)^4) ≤ 1/10)
    (x : ComplexSlots J (l+1)) {r : ℕ} {c δ b CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (bp : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ e : MarkLayout (l+1) (l+1-2),∀ (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x) ≤ b) :
    let T := tq r c δ b (cLength x)/Real.sqrt (slabVolume n M)
    projection194 p a s x (∑ j : Fin (l+1),mB ν ε j l rb T (layerSize x)) ∧
      ∀ ρ o E q,DiagonalGradeEstimate (k:=l) U ν 1 ε ρ o E q →
        ∀ y : symmetricTensors J (l+1),y.val=harmonicAction U x →
          layerSize ((E y).val-act194 (normalizedGram U (gibbs n M ν 1 ε)) y.val) ≤
            2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((l+1:ℕ):ℝ)+1)^2)*ε*
              (∑ j : Fin (l+1),(l+1)*(CL*mB ν ε j l rb T (layerSize x))) := by
  intro T
  obtain ⟨lo,hi⟩ := lower_q p a s rb x ha hal hL h1 bp hc hδ read
  obtain ⟨B,right,_,bound⟩ := principal_gram_inverse (n:=n) (M:=M)
    p zero_le_one a s (le_refl l) le_rfl sm
  refine ⟨project194 p a s sm B right bound x (columns194 p a s x lo).2,?_⟩
  intro ρ o E q diag y hy
  rw [diagonal_identify194 p a s B right diag]
  have nn : 0 ≤ ∑ j : Fin (l+1),(l+1)*(CL*mB ν ε j l rb T (layerSize x)) :=
    (sum_nonneg fun _ _ => layer_size_nonneg _).trans hi
  exact correction194 p a s B bound y.val nn (columns194 p a s y.val (hy ▸ hi)).1

/-- The bound of one sliced block of `slices_q`. -/
def sB' (ν ε : ℝ) (j l rb : ℕ) (T X : ℝ) : ℝ :=
  ε*(cost194 ν j l*(Real.sqrt (count194 rb)*(forwardCost ν 1^(l-2)*T)+
    Real.exp (-rate194 ν (j+l)*rb)*(forwardCost ν 1^l*X)))

include p a s in
/-- **Quantitative `slice_projection_same220`.** -/
theorem slice_projection_q (rb : ℕ) {L : ℕ}
    (sm : ε*Real.exp (max 0 (degreeExponent ν 1)*((L:ℝ)+1)^4) ≤ 1/10)
    (x : ComplexSlots J (L+1+1)) {r : ℕ} {c δ b CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (bp : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ e : MarkLayout (L+1+1) (L+1-2+1),∀ (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x) ≤ b) :
    let T := tq r c δ b (cLength x)/Real.sqrt (slabVolume n M)
    (∑ i,∫ z,‖lowSlice194 p a s x i z‖^2 ∂(gibbs n M ν 1 ε))/slabVolume n M ≤
      8*(∑ j : Fin (L+1),sB' ν ε j (L+1) rb T (layerSize x))^2 := by
  intro T
  refine (slice_project194 p a s sm x (r:=∑ j : Fin (L+1),sB' ν ε j (L+1) rb T (layerSize x)) ?_).2
  refine sum_le_sum fun j _ => ?_
  have b0 := slices_q p a s j.val false rb x ha hal hL h1 bp hc hδ read
  simpa only [lower_action194 _ _ _ j.isLt,power194,Bool.false_eq_true,if_false,sB'] using b0

end
end SlabHeat3D.EulerSum
