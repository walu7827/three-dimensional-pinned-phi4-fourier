import SlabHeat3D.Read192Timed
import SlabHeat3D.Read192Chart
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

private theorem approx_norm192 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A B : Matrix ι κ ℝ} {C η : ℝ} (ha : ‖A‖≤C) (h : ‖A-B‖≤η) (e : η≤1) :
    ‖B‖≤C+1 := by
  have b := norm_sub_le A (A-B)
  rw [sub_sub_cancel] at b
  exact b.trans (add_le_add ha (h.trans e))

/-- Express a row in terms of the initial position and momentum readings
of (193). Locality applies to the weights L, before multiplying by U⁻¹. -/
def oldRow192 (B : Mat) (L : Matrix S J ℝ) : Matrix S J ℝ := L*shortChart B⁻¹

theorem old_row_expand192 (B : Mat) (L : Matrix S J ℝ) (i : S) (x : J) :
    oldRow192 B L i x=
      (∑ j,L i (.inl j)*readingRowAt B 0 false j x)+
      ∑ j,L i (.inr j)*readingRowAt B 0 true j x := by
  rw [oldRow192,mul_apply,Fintype.sum_sum_type]
  simp only [short_chart_entry,reading_row_zero,siteReadingRow,↓reduceIte,Bool.false_eq_true]

theorem old_approx192 {t : ℝ} (ht : 0≤t) {δ : ℝ} (hd : 0<δ) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (c : Bool),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ L : Matrix (Site n M) (SlabCoord (Site n M)) ℝ,
        near192 id site192 r L ∧ ‖L‖≤readingScale ν*forwardCost ν 1+1 ∧
        ‖rowMatrix192 B t c-oldRow192 B L‖≤δ := by
  have cp := (reading_scale_pos ν).le
  have fp := zero_le_one.trans (forward_cost_one (ν:=ν) (g:=1) zero_le_one)
  have ip : 0<1+1/ν := by positivity
  let b := min 1 (δ/(1+1/ν))
  have bp : 0<b := by unfold b; positivity
  obtain ⟨η,hη,mul⟩ := product_accuracy192 cp fp bp
  obtain ⟨r,h⟩ := row_approx192 p ht hη
  obtain ⟨P,_,g⟩ := roots192 p hη
  refine ⟨r+P.natDegree,?_⟩
  intro n M _ ε a s c
  let B := hartreeEnergyRoot n M p zero_le_one a s
  let D := Polynomial.aeval (physicalHartree n M p zero_le_one a s) P
  obtain ⟨G,hg,eg⟩ := h n M a s c
  obtain ⟨near,_,e,_⟩ := g n M a s
  let L := G*shortChart D
  have x := row_norm192 (n:=n) (M:=M) p a s ht c
  have y := chart_norm192 (n:=n) (M:=M) p a s
  have err : ‖rowMatrix192 B t c*shortChart B-L‖≤b :=
    mul _ _ _ _ x y eg (chart_error192 hη.le e)
  refine ⟨L,near_product192 hg (chart_near192 near),
    approx_norm192 ((l2_opNorm_mul _ _).trans (mul_le_mul x y (norm_nonneg _) cp))
      err (min_le_left _ _),?_⟩
  have inv := (short_chart_inverse B (physical_energy_root_posDef p zero_le_one a s)).1
  have q := l2_opNorm_mul (rowMatrix192 B t c*shortChart B-L) (shortChart B⁻¹)
  rw [Matrix.sub_mul,Matrix.mul_assoc,inv,Matrix.mul_one] at q
  exact q.trans ((mul_le_mul err (chart_inverse_norm192 (n:=n) (M:=M) p a s) (norm_nonneg (shortChart B⁻¹)) bp.le).trans
    ((le_div_iff₀ ip).mp (min_le_right _ _)))

/-- R22, the two replacements in the mixed case of (192). Choose one
radius for the birth-to-read matrix and the initial physical rows. The
two marked components may be different. Both errors act on full arrays. -/
theorem mixed_rows192 {t : ℝ} (ht : 0≤t) {δ : ℝ} (hd : 0<δ) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (c d : Bool),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ (F : Matrix (Site n M) (Site n M) ℝ)
        (L : Matrix (Site n M) (SlabCoord (Site n M)) ℝ),
        range192 r F ∧ near192 id site192 r L ∧
        ‖F‖≤readingScale ν ^ 2+1 ∧ ‖L‖≤readingScale ν*forwardCost ν 1+1 ∧
        ArrayOperatorBound (fun i j => newLegEntry B t c i j-F i j) δ ∧
        ArrayOperatorBound (fun j x => readingRowAt B t d j x-oldRow192 B L j x) δ := by
  obtain ⟨r,h⟩ := fresh_approx192 p ht (lt_min zero_lt_one hd)
  obtain ⟨v,g⟩ := old_approx192 p ht hd
  refine ⟨max r v,?_⟩
  intro n M _ ε a s c d
  let B := hartreeEnergyRoot n M p zero_le_one a s
  obtain ⟨F,hf,ef⟩ := h n M a s c
  obtain ⟨L,hl,bl,el⟩ := g n M a s d
  have b : ‖freshMatrix192 B t c‖≤readingScale ν ^ 2 := by
    rw [fresh_product192,sq]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [transpose_norm192]
    exact mul_le_mul (row_norm192 p a s le_rfl false) (row_norm192 p a s ht c)
      (norm_nonneg _) (reading_scale_pos ν).le
  exact ⟨F,L,fun i j far => hf i j (lt_of_le_of_lt (le_max_left _ _) far),
    fun i j far => hl i j (lt_of_le_of_lt (le_max_right _ _) far),
    approx_norm192 b ef (min_le_left _ _),bl,array192 (ef.trans (min_le_right _ _)),array192 el⟩

end
end SlabHeat3D.EulerSum
