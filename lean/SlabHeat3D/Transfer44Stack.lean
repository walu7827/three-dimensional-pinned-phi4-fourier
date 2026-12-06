import SlabHeat3D.Transfer44Native
import SlabHeat3D.Transfer44Apply
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

local notation "Rows" => S → J → ℂ

def size44 (A : J → J → ℂ) := (Real.sqrt Vol)⁻¹*rowHS A

theorem size44_nonneg (A : J → J → ℂ) : 0≤size44 A :=
  mul_nonneg (by positivity) (row_hs_nonneg _)

theorem size44_compare (A B : J → J → ℂ) : size44 A≤rowGap Vol A B+size44 B := by
  unfold size44 rowGap
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa only [sub_add_cancel] using row_hs_add (A-B) B)
    (by positivity)

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

/-- Insert the two uncontracted rows back into each exchange. -/
theorem transfer44_stack (X Y : Mat) (d : ℝ) {P Q : Rows} {b : ℝ}
    (k : 0≤b) (u : ReturnFrame P b) (v : ReturnFrame Q b) :
    size44 (sameTrace44 (scalarPosition44 d) false
      (exchangeBlock44 (cov44 U) (chartRows44 U X) (chartRows44 U Y) P Q))≤
      b*b*|d| * rms44 (X*switch44 (complexChart U⁻¹)*Yᵀ) := by
  let A := X*switch44 (complexChart U⁻¹)*Yᵀ
  let z := fun i : S => (d:ℂ)*A (.inl i) (.inl i)
  have h := return_frame_flip (mul_nonneg k k) (stack44_frame k k u v) z
  have e (x y : J) : sameTrace44 (scalarPosition44 d) false
      (exchangeBlock44 (cov44 U) (chartRows44 U X) (chartRows44 U Y) P Q) x y=
        ∑ i,z i*stack44 P Q i (x,y) := by
    simp only [same44_positions,scalarPosition44,if_true,←mul_sum,
      transfer44_exchange p a s,z,A,stack44,mul_assoc]
  simp only [z,length_mul,Complex.norm_real,Real.norm_eq_abs] at h
  unfold size44 rowHS
  simp_rw [e]
  exact (mul_le_mul_of_nonneg_left h (show 0≤(Real.sqrt Vol)⁻¹ by positivity)).trans_eq
    (by unfold rms44 A; ring)

theorem transfer44_scalar (A : Mat) (d : ℝ) {K t : ℝ} (k : 0≤K)
    (h : PairBound A K) (ht : 0≤t) :
    size44 (positionTrace44 U (scalarPosition44 d) A t)≤
      9*(longRows44 ν K*longRows44 ν K*|d|)*
        (rms44 (pairBoard44 U t (complexChart U⁻¹) (complexChart U⁻¹) (switch44 (complexChart U⁻¹)))+
         rms44 (pairBoard44 U t (complexChart U⁻¹) (moveRows44 A) (switch44 (complexChart U⁻¹)))) := by
  let P := native44 U A t 0
  let Q := native44 U A t 3
  let f := fun R Y Z => sameTrace44 (scalarPosition44 d) false (exchangeBlock44 (cov44 U) P R Y Z)
  have e : positionTrace44 U (scalarPosition44 d) A t=
      fun x y => 9*(f P P Q x y+f Q P P x y) :=
    funext fun x => funext fun y => same44_native p a s _ A false t x y
  obtain ⟨x,y⟩ := transfer44_rows p a s A t
  have b := (long44_rows p a s k h t ht).1
  have u := transfer44_stack p a s (d:=d) (k:=long_rows44_nonneg ν K) (u:=b 0) (v:=b 3)
    (X:=complexChart U⁻¹*evolutionMatrix U t) (Y:=complexChart U⁻¹*evolutionMatrix U t)
  have v := transfer44_stack p a s (d:=d) (k:=long_rows44_nonneg ν K) (u:=b 0) (v:=b 0)
    (X:=complexChart U⁻¹*evolutionMatrix U t) (Y:=moveRows44 A*evolutionMatrix U t)
  rw [←x] at u
  rw [←x,←y] at v
  have add : size44 (f P P Q+f Q P P)≤size44 (f P P Q)+size44 (f Q P P) := by
    unfold size44
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (row_hs_add _ _) (by positivity)
  rw [e,show size44 (fun x y => 9*(f P P Q x y+f Q P P x y))=
      9*size44 (f P P Q+f Q P P) by
        simp only [size44,rowHS,Pi.add_apply,length_mul]
        norm_num
        ring]
  rw [mul_assoc (9:ℝ),mul_add (longRows44 ν K*longRows44 ν K*|d|)]
  exact mul_le_mul_of_nonneg_left (add.trans (add_le_add u v)) (by norm_num)

end
end SlabHeat3D.EulerSum
