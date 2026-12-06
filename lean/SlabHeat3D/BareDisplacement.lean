import SlabHeat3D.BareGridAction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
local notation "Sq" => Matrix J J ℂ
local notation "TG" => Function.HasTemperateGrowth
local notation "unitRow" => (fun b : J => (Pi.single b 1 : J → ℝ))
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "ρ" => referenceGibbs W
local notation "D" => decodeEnergy W⁻¹
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

local notation "Side" => PacketPoint → Bool → ℂ

def barePositionSide (ν t : ℝ) : Side := fun z => barePositionSymbol ν t z false

def bareWorkSide (ν : ℝ) (f : PacketPoint → ℂ) (t : ℝ) : Side := fun z =>
  let H : Matrix Bool Bool ℂ := branchMatrix f z
  ((-H)*bareFlowSymbol ν t z) true

def bareEndSide (ν : ℝ) (h : PacketPoint → ℂ) : Side := fun z =>
  let H : Matrix Bool Bool ℂ := branchMatrix h z
  (barePositionSymbol ν 0 z*H) false

/-- Both contractions at the same displacement. P and R are the
position rows. V and S are the respective special rows. -/
def bareDisplacement (X : ℝ) (P V R S : Side) (d : I) :=
  let line := fun F G => bareGridLine X (shiftLink F G) d
  6*line P R^3*line V S+18*line P R^2*line V R*line P S

theorem bare_origin_sum (F : I → ℂ) :
    (∑ x : I,∑ y : I,F (-x+y))/(slabVolume n M:ℂ)=∑ d,F d := by
  have v : (Fintype.card I:ℂ)=(slabVolume n M:ℂ) := by
    rw [Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
    push_cast
    ring
  have p : (slabVolume n M:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  have a (x : I) : (∑ y,F (-x+y))=∑ d,F d := Equiv.sum_comp (Equiv.addLeft (-x)) F
  simp_rw [a,sum_const,card_univ,nsmul_eq_mul,v]
  field_simp

theorem bare_mixed_unit (A : J → ℂ) : bareMixedRow unitRow A=A := by
  funext j
  simp [bareMixedRow,Finset.sum_apply,bareComplexLeg,Pi.single_apply,apply_ite Complex.ofReal,mul_ite]

theorem bare_position_side_row (hν : 0<ν) (t : ℝ) (x : I) :
    bareComplexLeg (barePositionAt ν t x)=barePositionMatrix ν t (energyIndex false x) :=
  funext fun j => (bare_two_time_position hν t x j).symm

theorem bare_zero_side_row (hν : 0<ν) (x : I) :
    bareComplexLeg (aRow x)=barePositionMatrix ν 0 (energyIndex false x) := by
  simpa only [barePositionAt,bareLeg,bare_rotation_zero hν,transpose_one,one_mulVec] using
    bare_position_side_row hν 0 x

theorem bare_work_side_row (H : Sq) (t : ℝ) (x : I) :
    bareMixedRow (bareUnitAt ν t) (bareWorkRows H x)=
      ((-H)*complexStiffness (bareRotation ν t) : Sq) (energyIndex true x) := by
  funext j
  simp only [bareMixedRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,bareComplexLeg,
    bareUnitAt,bareLeg,mulVec_single_one,Matrix.mul_apply,Matrix.neg_apply]
  rfl

theorem bare_end_side_row (hν : 0<ν) (H : Sq) (x : I) :
    bareEndRows ν H x=(barePositionMatrix ν 0*H : Sq) (energyIndex false x) := by
  funext b
  rw [Matrix.mul_apply,←bare_zero_side_row hν]
  rfl

/-- Translation invariance cancels the one physical volume. Each of
the four Fourier coefficients still contains its own grid average. -/
theorem bare_per_site_displacement (hν : 0<ν) (f : PacketPoint → ℂ) (X t : ℝ)
    {A : Sq} {F : PacketPoint → Matrix Bool Bool ℂ} (a : BareGridAction X A F) (i : Bool) :
    barePerSiteKernel ν f X t (fun x => A (energyIndex i x))=
      ∑ d : I,bareDisplacement X (barePositionSide ν 0) (fun z => F z i)
        (barePositionSide ν t) (bareWorkSide ν f t) d := by
  have p := bare_action_position (n:=n) (M:=M) hν X 0
  have r := bare_action_position (n:=n) (M:=M) hν X t
  have s := bare_action_mul (bare_action_neg (bare_action_branch (n:=n) (M:=M) f X))
    (bare_action_flow hν X t)
  let disp : I → ℂ := bareDisplacement X (barePositionSide ν 0) (fun z => F z i)
    (barePositionSide ν t) (bareWorkSide ν f t)
  refine Eq.trans ?_ (bare_origin_sum disp)
  unfold barePerSiteKernel bareKernelSum
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [bare_zero_side_row hν,bare_mixed_unit,bare_position_side_row hν,bare_work_side_row,
    bareRowKernel,bare_action_link p r,bare_action_link a s,bare_action_link a r,bare_action_link p s]
  rfl

end
end SlabHeat3D
