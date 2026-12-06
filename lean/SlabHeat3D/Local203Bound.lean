import SlabHeat3D.Local203Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
variable {B : ℝ}
local notation "R₀" => growingWindows B n
local notation "z" => ((Real.sqrt n:ℂ)⁻¹)

theorem gap_bound203 (hn : 0<n) (hb : 0<B) (hp : 0<ε)
    (η : ℝ) (x : ComplexSlots J 2) (j : ℕ) {b : ℝ}
    (hx : tensorEstimate201 U η (slabV195 U B (η/n) x j).val b)
    {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0)) (q : ∀ t,0<t → 0≤f t)
    (d : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),‖kernel197 U t true‖≤f t) :
    layerSize (z^(j+1) • gap203 p a s B η x j)≤
      ((layerPred j+3:ℕ):ℝ)*b*(ε*staticCost203 ν+6*tail203 f n (R₀ (j+1)) η) := by
  have w := window193 hb hn (j+1) (η/n)
  have r : R₀ (j+1)≤(B+1)*n :=
    (w.2.2.1 (by omega)).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
  rw [scaled203]
  refine (sub201 _ _).trans ?_
  rw [smul_layer_size,show ‖(6:ℂ)‖=6 by norm_num]
  have u := (old_size203 p a s hp j (slabV195 U B (η/n) x j).val).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.1
      (mul_nonneg a (static_pos203 ν))) (Nat.cast_nonneg _))
  have v := integral203 p a s w.1 r _ hx i q d
  exact (add_le_add u (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ)≤6))).trans_eq (by ring)

/-- The difference inside the true Gibbs pairing at layer l=j+1,
including the common coefficient ε^l from (199). -/
def paired203 (B η : ℝ) (x : ComplexSlots J 2) (j : ℕ) :=
  (ε:ℂ)^(j+1)*sourceRead ν 1 ε (B*n) (η/n)
    (physicalGrade p zero_le_one a U (gap203 p a s B η x j))

theorem paired_bound203 (hn : 0<n) (hb : 0≤B) (η : ℝ) (x : ComplexSlots J 2) (j : ℕ)
    (sm : ε*Real.exp (fullGradeExponent ν 1*(((layerPred j+3:ℕ):ℝ)+1)^4)≤1/10)
    {H : ℝ} (h : ε*Real.sqrt n≤H) :
    ‖paired203 p a s B η x j‖≤
      H^(j+1)*readCost196 B (layerPred j+3)*layerSize (z^(j+1) • gap203 p a s B η x j) := by
  let y := gap203 p a s B η x j
  have sn : 0<Real.sqrt n := by positivity
  have pos : 0≤readCost196 B (layerPred j+3) := by unfold readCost196; positivity
  have u := read_bound199 p a s hn hb η sm y
  rw [paired203,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,
    smul_layer_size,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sn,inv_pow]
  refine (mul_le_mul_of_nonneg_left u (pow_nonneg a _)).trans ?_
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg a sn.le) h (j+1))
    (mul_nonneg pos (layer_size_nonneg y))
  rw [mul_pow] at v
  change _≤_ * (_ * layerSize y)
  field_simp
  simpa only [mul_assoc,mul_comm,mul_left_comm] using v

end
end SlabHeat3D.EulerSum
