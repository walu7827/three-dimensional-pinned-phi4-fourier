import SlabHeat3D.Avg196Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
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
variable {k : ℕ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Rowsₙ" => fun n => Matrix (Iₙ n) (Jₙ n) ℝ

private theorem trans_flow196 {t : ℝ} (ht : 0≤t) :
    Local194 (fun n s => (propMatrix192 (W n s) t)ᵀ) := by
  refine ⟨⟨1,zero_le_one,Eventually.of_forall fun n s => ?_⟩,?_⟩
  · rw [transpose_norm192]
    exact op192 zero_le_one (coefficient_array_contract p zero_le_one (a n) s ht)
  intro δ hd
  obtain ⟨r,h⟩ := flow192 p t hd
  refine ⟨r,Eventually.of_forall fun n s => ?_⟩
  obtain ⟨F,f,e⟩ := h n (m n) (a n) s
  exact ⟨Fᵀ,near_transpose192 f,by rw [←Matrix.transpose_sub,transpose_norm192]; exact e⟩

/-- The unmarked new leg propagates as a coefficient. Express its
finite-range approximation in physical position and momentum rows. -/
theorem third_rows196 {t : ℝ} (ht : 0≤t) :
    ∃ C : ℝ,0≤C ∧ ∀ δ : ℝ,0<δ → ∃ r : ℕ,∀ᶠ n in atTop,∀ s,
      ∃ L : Rowsₙ n,near192 id site192 r L ∧ ‖L‖≤C ∧
        ‖Matrix.of (initialReading (W n s) t)‖≤C ∧
        ‖Matrix.of (initialReading (W n s) t)-oldRow192 (W n s) L‖≤δ := by
  obtain ⟨C,hc,h⟩ := rows194 p a (product194 (inverse194 (m:=m) p a) (trans_flow196 p a ht))
  refine ⟨C,hc,fun δ hd => ?_⟩
  obtain ⟨r,z⟩ := h δ hd
  refine ⟨r,?_⟩
  filter_upwards [z] with n u
  intro s
  let V := W n s
  have eq : pick194 (shortChart V⁻¹*(propMatrix192 V t)ᵀ) false=Matrix.of (initialReading V t) := by
    ext i x
    change (∑ y,shortChart V⁻¹ (.inl i) y*coefficientEntry V t x y)=_
    rw [Matrix.of_apply,initialReading,←coefficient_entry_apply]
    refine sum_congr rfl fun y _ => ?_
    have e := congrFun (congrFun (pick_chart194 V false) i) y
    change shortChart V⁻¹ (.inl i) y=readingRowAt V 0 false i y at e
    rw [e,reading_row_zero,position_site_row,mul_comm]
  obtain ⟨L,f,b,d,_,q⟩ := u s false
  rw [eq] at d q
  exact ⟨L,f,b,d,q⟩

end
end SlabHeat3D.EulerSum
