import SlabHeat3D.Local215Offsets
import SlabHeat3D.Tower214Product
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

local notation "C" => (energyDriftMatrix W)ᵀ

def outside215 (U : Mat) (F : G) := shortChart U⁻¹ * F * shortChart U

private theorem read_entry215 (U : Mat) (h : ℝ) (b : Bool) (i : I) (x : J) :
    readingRowAt U h b i x=(shortChart U⁻¹ * propMatrix192 U h) (energyIndex b i) x := by
  rw [readingRowAt,Matrix.mul_apply]
  simp only [short_chart_entry,siteReadingRow,energyIndex,propMatrix192]

/-- Move a commuting factor to the physical side of a timed reading.
The same weights work for every supplementary harmonic time h. -/
theorem read_expand215 (F : G) (e : Commute C F) (h : ℝ) (b : Bool) (i : I) (x : J) :
    (∑ y,readingRowAt W h b i y*F y x)=
      ∑ c : Bool,∑ u ∈ steps215 n M,weight215 (outside215 W F) b c i u*
        readingRowAt W h c (shift192 n M u i) x := by
  have comm : propMatrix192 W h*F=F*propMatrix192 W h := by
    rw [propMatrix192,coefficient_exp192]
    exact (e.smul_left h).exp_left.eq
  have eq : (shortChart W⁻¹*propMatrix192 W h)*F=
      outside215 W F*(shortChart W⁻¹*propMatrix192 W h) := by
    rw [Matrix.mul_assoc,comm,outside215,Matrix.mul_assoc (shortChart W⁻¹*F),
      ←Matrix.mul_assoc (shortChart W), (short_chart_inverse W
        (physical_energy_root_posDef p zero_le_one a s)).1,one_mul,Matrix.mul_assoc]
  simp_rw [read_entry215]
  rw [←Matrix.mul_apply,eq,Matrix.mul_apply,Fintype.sum_sum_type,Fintype.sum_bool,add_comm]
  exact congrArg₂ (· + ·)
    (expand215 (outside215 W F) b true i (fun j => (shortChart W⁻¹*propMatrix192 W h) (.inr j) x))
    (expand215 (outside215 W F) b false i (fun j => (shortChart W⁻¹*propMatrix192 W h) (.inl j) x))

/-- Apply the offset expansion directly to a marked leg of (216).
Only the harmonic time t+h remains on the shifted row. -/
theorem dressed_read215 (P Q : RealPoly211) (t h : ℝ) (b : Bool) (i : I) (x : J) :
    (∑ y,readingRowAt W h b i y*NormedSpace.exp (t • drift214 W ε P Q) y x)=
      ∑ c : Bool,∑ u ∈ steps215 n M,
        weight215 (outside215 W (NormedSpace.exp ((ε^2*t) • board211 P Q C))) b c i u*
          readingRowAt W (t+h) c (shift192 n M u i) x := by
  rw [←read_expand215 p a s _ (((board_comm214 p a s P Q).smul_right (ε^2*t)).exp_right)]
  simp_rw [split214 p a s,Matrix.mul_apply,reading_row_add W h t,propMatrix192,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  exact sum_comm

end
end SlabHeat3D.EulerSum
