import SlabHeat3D.MeanDiagonal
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
local notation "Vol" => slabVolume n M

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "P" => native44 U
local notation "E" => energyPair44 U ν ε
local notation "X₀" => complexChart U⁻¹

def right151 (W : Root) (A : Mat) (w : Fin 4) :=
  if w=3 then moveRows44 A else complexChart W⁻¹

theorem rows151 (A : Mat) (t : ℝ) (w : Fin 4) :
    P A t w=chartRows44 U (right151 U A w*evolutionMatrix U t) := by
  obtain ⟨x,y⟩ := transfer44_rows p a s A t
  fin_cases w
  · exact x
  · exact x
  · exact x
  · exact y

/-- Only strict pairs from (150) occur. Thus the first row always
reads position, and the second may read the Hessian. -/
theorem estimate151 (hp : 0<ε) {A : Mat} {d t : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0≤t) {v w : Fin 4} (lt : v<w) :
    siteRMS44 (rate151 U K Δ ε A v w t)≤
      (6*longRows44 ν d^3*gapCost149 ν)*ε+
      rms44 (pairBoard44 U t X₀ (right151 U A w) E) := by
  have x := rows151 p a s A t v
  rw [right151,if_neg (by omega : v≠3)] at x
  have e := rate151_entry p a s hp A v w t _ _ x (rows151 p a s A t w)
  rw [funext e]
  refine (site44_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [site44_mul]
  refine (mul_le_mul_of_nonneg_left (small151 p a s k h ht v w) (norm_nonneg _)).trans_eq ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  norm_num
  field_simp
  ring

def major151 (ν d : ℝ) :=
  |symCost149 ν*(longRows44 ν d^4+2*longRows44 ν d^3)|

theorem bound151 (hp : 0<ε) {A : Mat} {d t : ℝ} (k : 0≤d) (h : PairBound A d)
    (ht : 0≤t) (v w : Fin 4) :
    siteRMS44 (rate151 U K Δ ε A v w t)≤major151 ν d := by
  apply site44_sup (abs_nonneg _)
  intro i
  have e := (r17_150_bounds p a s hp k h ht v w i).1
  rw [rate151,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  exact ((le_add_of_nonneg_left (norm_nonneg _)).trans e).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) a)

theorem continuous151 (A : Mat) (v w : Fin 4) :
    Continuous (fun t => siteRMS44 (rate151 U K Δ ε A v w t)) := by
  apply continuous_const.mul
  apply reading_length_cont
  intro i
  simp only [rate151,fun t => (r17_150 p a s A v w i t).deriv,cPair,returnMomentum,rowJoin]
  have c := native44_cont U A
  fun_prop

theorem square151 (f : S → ℂ) :
    siteRMS44 f^2=(∑ i,‖f i‖^2)/Vol := by
  rw [siteRMS44,mul_pow,inv_pow,Real.sq_sqrt (slab_volume_pos.le),c_length_sq,cMass,
    div_eq_inv_mul]

end
end SlabHeat3D.EulerSum
