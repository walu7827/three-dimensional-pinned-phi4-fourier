import SlabHeat3D.Read192Flow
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

def rowMatrix192 (B : Mat) (t : ℝ) (c : Bool) : Matrix S J ℝ := readingRowAt B t c

theorem row_norm192 {t : ℝ} (ht : 0≤t) (c : Bool) :
    ‖rowMatrix192 U t c‖≤readingScale ν :=
  op192 (reading_scale_pos ν).le (timed_analysis p zero_le_one a s ht c)

theorem row_approx192 {t : ℝ} (ht : 0≤t) {δ : ℝ} (hd : 0<δ) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (c : Bool),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ L : Matrix (Site n M) (SlabCoord (Site n M)) ℝ,
        near192 id site192 r L ∧ ‖rowMatrix192 B t c-L‖≤δ := by
  obtain ⟨η,hη,mul⟩ := product_accuracy192 (reading_scale_pos ν).le zero_le_one hd
  obtain ⟨r,h⟩ := birth_rows192 p hη
  obtain ⟨d,g⟩ := flow192 p t hη
  refine ⟨r+d,?_⟩
  intro n M _ ε a s c
  let B := hartreeEnergyRoot n M p zero_le_one a s
  obtain ⟨_,L,_,hl,_,el⟩ := h n M a s c
  obtain ⟨G,hg,eg⟩ := g n M a s
  have eq : rowMatrix192 B t c=rowMatrix192 B 0 c*propMatrix192 B t := by
    ext i x
    change readingRowAt B t c i x=∑ y,readingRowAt B 0 c i y*coefficientEntry B t y x
    simp_rw [reading_row_zero]
    rfl
  let D : Matrix (Site n M) (SlabCoord (Site n M)) ℝ := L
  have localD : near192 id site192 r D := hl
  have er : ‖rowMatrix192 B 0 c-D‖≤η := op192 hη.le el
  have normG : ‖propMatrix192 B t‖≤1 :=
    op192 zero_le_one (coefficient_array_contract p zero_le_one a s ht)
  refine ⟨D*G,near_product192 localD hg,?_⟩
  rw [eq]
  exact mul _ D _ G (row_norm192 p a s le_rfl c) normG er eg

def freshMatrix192 (B : Mat) (t : ℝ) (c : Bool) : Mat := newLegEntry B t c

/-- Birth site first, observation site second. -/
theorem fresh_product192 (B : Mat) (t : ℝ) (c : Bool) :
    freshMatrix192 B t c=rowMatrix192 B 0 false*(rowMatrix192 B t c)ᵀ := by
  ext i j
  change newLegEntry B t c i j=∑ x,readingRowAt B 0 false i x*readingRowAt B t c j x
  simp_rw [reading_row_zero,position_site_row]
  have e := new_leg_shift B 0 t c i j
  rw [zero_add,initialReading,oneCoefficientFlow,zero_smul,NormedSpace.exp_zero] at e
  rw [←e,dotProduct_comm]
  rfl

theorem fresh_approx192 {t : ℝ} (ht : 0≤t) {δ : ℝ} (hd : 0<δ) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4) (c : Bool),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ F : Matrix (Site n M) (Site n M) ℝ,
        range192 r F ∧ ‖freshMatrix192 B t c-F‖≤δ := by
  have cp := (reading_scale_pos ν).le
  obtain ⟨η,hη,mul⟩ := product_accuracy192 cp cp hd
  obtain ⟨r,h⟩ := row_approx192 p le_rfl hη
  obtain ⟨d,g⟩ := row_approx192 p ht hη
  refine ⟨r+d,?_⟩
  intro n M _ ε a s c
  obtain ⟨L,hl,el⟩ := h n M a s false
  obtain ⟨G,hg,eg⟩ := g n M a s c
  refine ⟨L*Gᵀ,near_product192 hl (near_transpose192 hg),?_⟩
  rw [fresh_product192]
  apply mul _ _ _ _ (row_norm192 p a s le_rfl false) _ el
  · rw [←Matrix.transpose_sub,transpose_norm192]
    exact eg
  · rw [transpose_norm192]
    exact row_norm192 p a s ht c

end
end SlabHeat3D.EulerSum
