import SlabHeat3D.Period44Green
import SlabHeat3D.Period44Volume
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "K" => physicalHartree n M hν zero_le_one he hs
local notation "Sq" => Matrix S S ℂ

local notation "P₀" => barePeriodic ν n M
local notation "Vol" => slabVolume n M

/-- The two ordinary products straddle an entrywise cube. Each of the
five differences costs one normalized HS error and four bounded factors. -/
def positionLead44 (A : Root) : Sq :=
  Matrix.of fun i j => ((6*(A*(cubeGreen44 A*A)) i j:ℝ):ℂ)

theorem period44_product {A B : Root} {a e : ℝ}
    (h : RowHSApprox Vol (complexStiffness A) (complexStiffness B) a e) :
    rowGap Vol (positionLead44 A) (positionLead44 B)≤30*a^4*e := by
  have c : RowHSApprox Vol (complexStiffness (cubeGreen44 A))
      (complexStiffness (cubeGreen44 B)) (a*a*a) (a*(a*e+a*e)+a*a*e) := by
    change RowHSApprox Vol (fun i j => ((A i j^3:ℝ):ℂ)) (fun i j => ((B i j^3:ℝ):ℂ)) _ _
    simpa only [complexStiffness,Matrix.map_apply,
      Complex.ofRealHom_eq_coe,Complex.ofReal_pow,Complex.ofReal_mul,pow_succ,pow_zero,one_mul] using
      row_approx_product (row_approx_product h h) h
  have g := row_gap_scale (period44_mul h (period44_mul c h)).gap (6:ℂ)
  have eq (X : Root) : (fun i j => positionLead44 X i j)=
      fun i j => (6:ℂ)*complexStiffness (X*(cubeGreen44 X*X)) i j := by
    funext i j
    simp [positionLead44,complexStiffness]
  change rowGap Vol (fun i j => positionLead44 A i j) (fun i j => positionLead44 B i j)≤_
  rw [eq,eq]
  refine g.trans_eq ?_
  norm_num
  ring

def scaledPosition44 (W : Root) (ν ε : ℝ) : Sq :=
  Matrix.of fun i j => delta44 W ν ε (.inl i) (.inl j)/(ε:ℂ)^2

def periodError44 (ν ε : ℝ) (n : ℕ) :=
  (1/ν^2)*(ε*staticCost44 ν)+30*(1+1/ν^2)^4*greenError44 ν ε n

/-- R14 §4 applies the comparison following (95) to the whole physical
position block. No face is identified in the Gibbs integrals. -/
theorem period44_position (hp : 0<ε) :
    rowGap Vol (scaledPosition44 U ν ε) (positionLead44 P₀⁻¹)≤periodError44 ν ε n := by
  refine (period44_triangle _ (positionLead44 K⁻¹) _).trans
    (add_le_add ?_ (period44_product (period44_green hν he hs)))
  exact (period44_volume _).trans (r14_scaled_gap hν he hs hp)

end
end SlabHeat3D.EulerSum
