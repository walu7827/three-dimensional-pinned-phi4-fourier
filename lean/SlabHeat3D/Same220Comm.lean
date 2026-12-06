import SlabHeat3D.Same220Interior
import SlabHeat3D.Polar207Point
import SlabHeat3D.Poly211Transfer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J (k+3)
local notation "G" => Matrix J J ℝ
variable {ν ε ℓ B : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
local notation "C" => (energyDriftMatrix W)ᵀ
local notation "Z" => (Z206 (n:=n) (M:=M) ν)
local notation "T" => (infiniteBoard205 (n:=n) (M:=M) ν)
local notation "N" => ((n:ℝ)*ε^2)
local notation "L" => ((k+3:ℕ):ℝ)
local notation "H" => grade214 C (k+2)
local notation "A" => grade214 Z (k+2)
open Fin.CommRing

def open220 (U : Mat) (B : ℝ) (P Q : RealPoly211) :=
  board211 P Q (energyDriftMatrix U)ᵀ-localMatrix203 U (2*B)

def periodic220 (ν : ℝ) (P Q : RealPoly211) : G :=
  board211 P Q (bareSpin ν)ᵀ-D206 ν

/-- Sum (207) over the legs. All mixed legs cancel before estimating. -/
theorem all_comm220 (x : X) :
    slots203 x (comm207 C Z)=H (A x)-A (H x) := by
  change (∑ h,leg194 (comm207 C Z) h x)=_
  simp_rw [harmonic_comm207,←harmonic_grade219]
  rw [sum_sub_distrib,←map_sum]
  rfl

def difference220 (ℓ B : ℝ) (P Q : RealPoly211) : X →L[ℝ] X :=
  N • (grade214 (open220 W B P Q) (k+2)+(H).comp A)-
    ℓ • grade214 (periodic220 ν P Q) (k+2)

/-- Keep C Z inside the weak pairing. Only Z C is small in norm. -/
theorem split_same220 (P Q : RealPoly211) (x : X) :
    difference220 p a s ℓ B P Q x=
      N • (slots203 x (open220 W B P Q-periodic220 ν P Q+comm207 C Z)+A (H x))+
        (N-ℓ) • slots203 x (periodic220 ν P Q) := by
  simp only [difference220,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,map_add,map_sub,all_comm220,
    smul_add,smul_sub,sub_smul]
  have eq (D : G) : grade214 D (k+2) x=slots203 x D := rfl
  rw [eq (open220 W B P Q),eq (periodic220 ν P Q)]
  abel

theorem local_sum220 (P Q : RealPoly211) (x : X) {u : ℝ}
    (poly : ∀ h,layerSize (leg194 (board211 P Q C-board211 P Q (bareSpin ν)ᵀ) h x)≤u)
    (bulk : ∀ h,layerSize (leg194 (localMatrix203 W (2*B)-T) h x)≤u)
    (comm : ∀ h,layerSize (leg194 (comm207 C Z-(T-D206 ν)) h x)≤u) :
    layerSize (slots203 x (open220 W B P Q-periodic220 ν P Q+comm207 C Z))≤L*(3*u) := by
  let E := open220 W B P Q-periodic220 ν P Q+comm207 C Z
  change layerSize (∑ h,leg194 E h x)≤_
  refine (sum_size198 _).trans ?_
  have eq : E=(board211 P Q C-board211 P Q (bareSpin ν)ᵀ)-
      (localMatrix203 W (2*B)-T)+(comm207 C Z-(T-D206 ν)) := by
    unfold E open220 periodic220
    abel
  have b (h) : layerSize (leg194 E h x)≤3*u := by
    change layerSize ((mark204 h x) E)≤_
    rw [eq,map_add,map_sub]
    refine (add_size202 _ _).trans ?_
    exact (add_le_add ((sub_size194 _ _).trans (add_le_add (poly h) (bulk h))) (comm h)).trans_eq
      (by ring)
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun h _ => b h)

end
end SlabHeat3D.EulerSum
