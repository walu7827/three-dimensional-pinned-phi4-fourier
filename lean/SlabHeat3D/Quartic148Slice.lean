import SlabHeat3D.Quartic148Classes
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def posQuartic148 (V : Root) (l : S) (j : J) := (energyPositionRow V⁻¹ l j:ℂ)

def diagQuartic148 (V : Root) (D : Mat) (l : S) :=
  cPair D (posQuartic148 V l) (posQuartic148 V l)

def diagCost148 (ν : ℝ) := (1/ν)*(diffCost148 ν*(1/ν))

theorem diagQuartic148_bound (l : S) :
    ‖diagQuartic148 U (diff148 U G H) l‖≤diagCost148 ν*ε^2 := by
  have f : ReturnFrame (posQuartic148 U) (1/ν) := by
    simpa only [return_site_row] using return_position_frame (n:=n) (M:=M) p a s
  have c : 0≤diffCost148 ν := by
    have x := zero_le_one.trans (forward_cost_one (ν:=ν) (zero_le_one : (0:ℝ)≤1))
    exact mul_nonneg x (mul_nonneg (gap_cost44_nonneg p) x)
  have h := return_frame_column (framePair148 (by positivity) (mul_nonneg c (sq_nonneg ε))
    f f (diff148_frame p a s)) l
  let y := fun i => cPair (diff148 U G H) (posQuartic148 U i) (posQuartic148 U l)
  have e : ‖y l‖≤cLength y := by
    apply (sq_le_sq₀ (norm_nonneg _) (coeff_nonneg _)).mp
    rw [c_length_sq]
    exact single_le_sum (f:=fun i => ‖y i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  exact (e.trans h).trans_eq (by unfold diagCost148; ring)

/-- Read the selected momentum column, multiply by the diagonal
covariance difference and attach the single remaining q_l row. -/
def replaceQuartic148 (V : Root) (D : Mat) (v : Fin 4) (X : ComplexSlots J 4) :
    ComplexSlots J 4 :=
  fun y => ∑ l,diagQuartic148 V D l*labelSlice X (.inr l) v (slotTail y)*posQuartic148 V l (y 0)

theorem replaceQuartic148_size (v : Fin 4) (X : ComplexSlots J 4) :
    layerSize (replaceQuartic148 U (diff148 U G H) v X)≤
      (1/ν)*(diagCost148 ν*ε^2)*layerSize X := by
  let m := diagCost148 ν*ε^2
  let w := diagQuartic148 U (diff148 U G H)
  let Z := X ∘ slotPerm (Equiv.swap 0 v)
  have hm : 0≤m := (norm_nonneg _).trans (diagQuartic148_bound (n:=n) (M:=M) p a s 0)
  have f : ReturnFrame (posQuartic148 U) (1/ν) := by
    simpa only [return_site_row] using return_position_frame (n:=n) (M:=M) p a s
  have b (z : Fin 3 → J) :
      (∑ j,‖replaceQuartic148 U (diff148 U G H) v X (slotCons j z)‖^2)≤
        ((1/ν)*m)^2*∑ i,‖complexMomentumSlice Z i z‖^2 := by
    let r := fun i => w i*complexMomentumSlice Z i z
    have t := pow_le_pow_left₀ (coeff_nonneg _) (return_frame_flip (by positivity) f r) 2
    rw [c_length_sq,mul_pow,c_length_sq] at t
    simp only [replaceQuartic148,slot_head_cons,slot_tail_cons]
    refine t.trans ?_
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [cMass,mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold r
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (diagQuartic148_bound p a s i) 2) (sq_nonneg _)
  have y : cMass Z=cMass X := (slotPerm (Equiv.swap 0 v)).sum_comp (fun z => ‖X z‖^2)
  rw [layerSize,layerSize,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hm) (coeff_nonneg _))).mp
  rw [c_length_sq,mul_pow,c_length_sq,←y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slice_mass_le Z) (sq_nonneg _))
  rw [cMass,sum_slot_head,sum_comm]
  refine (sum_le_sum fun z _ => b z).trans_eq ?_
  rw [←mul_sum,sum_comm]
  rfl

end
end SlabHeat3D.EulerSum
