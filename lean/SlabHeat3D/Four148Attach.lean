import SlabHeat3D.Four148Shift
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
local notation "Mat" => Matrix J J ℂ

local notation "Edge" => S → S → ℂ
local notation "R" => S → J → ℂ

def fixedFour148 (same : Bool) (W : S → ℂ) (P Z X Y : Edge) (F D : R) : Mat :=
  Matrix.of fun c d => ∑ l,∑ i,
    P l i*(F l c*D (if same then l else i) d)*
      (W l*(Z l (if same then i else l)*(X l i*Y l i)))

/-- R17 §3, two i legs. The extra l leg is fixed. Read the HS
norm of the entrywise triple before reattaching the two free rows. -/
theorem twoFour148_size {W : S → ℂ} {P Z X Y : Edge} {F D : R}
    {k w r : ℝ} (k₁ : 1≤k) (q : 0≤w) (u : 0≤r) (h : ∀ l,‖W l‖≤w)
    (z : ∀ l,‖Z l l‖≤1) (g : ReturnFrame (fun l i => X l i*Y l i*P l i) r)
    (f : ReturnFrame F k) (d : ReturnFrame D k) :
    size44 (fixedFour148 false W P Z X Y F D)≤k*(k*(w*(k*r))) := by
  have p := zero_le_one.trans k₁
  let E := fun l i => W l*Z l l*(X l i*Y l i*P l i)
  have e : fixedFour148 false W P Z X Y F D=attachFour148 E F D := by
    ext c b
    simp only [fixedFour148,attachFour148,Matrix.of_apply,Bool.false_eq_true,if_false,E]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  apply attachFour148_size p f d (by positivity)
  intro l
  unfold E
  rw [length_mul,norm_mul]
  exact mul_le_mul ((mul_le_mul (h l) (z l) (norm_nonneg _) q).trans_eq (mul_one _))
    ((return_frame_column (return_frame_flip u g) l).trans (le_mul_of_one_le_left u k₁))
    (coeff_nonneg _) q

/-- R17 §3, three i legs. Read the diagonal against p(v) before
attaching the two copies of the position row at l. -/
theorem threeFour148_size {W : S → ℂ} {P Z X Y : Edge} {F D : R}
    {k w r : ℝ} (p : 0≤k) (q : 0≤w) (u : 0≤r) (h : ∀ l,‖W l‖≤w)
    (b : ReturnFrame P k) (g : ReturnFrame (fun l i => X l i*Y l i*Z l i) r)
    (f : ReturnFrame F k) (d : ReturnFrame D k) :
    size44 (fixedFour148 true W P Z X Y F D)≤k*(k*(w*(k*r))) := by
  let c := fun l => W l*∑ i,P l i*(X l i*Y l i*Z l i)
  let E : Edge := fun l => Pi.single l (c l)
  have e : fixedFour148 true W P Z X Y F D=attachFour148 E F D := by
    ext a t
    simp only [fixedFour148,attachFour148,Matrix.of_apply,if_true,E,Pi.single_apply,
      mul_ite,mul_zero,sum_ite_eq',Finset.mem_univ,c,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e]
  apply attachFour148_size p f d (by positivity)
  intro l
  have m : cLength (E l)=‖c l‖ := by
    simp [E,cLength,cMass,Pi.single_apply,apply_ite]
  rw [m]
  unfold c
  rw [norm_mul]
  exact mul_le_mul (h l) ((return_dot_norm _ _).trans
    (mul_le_mul (return_frame_column (return_frame_flip p b) l)
      (return_frame_column (return_frame_flip u g) l) (coeff_nonneg _) p)) (norm_nonneg _) q

end
end SlabHeat3D.EulerSum
