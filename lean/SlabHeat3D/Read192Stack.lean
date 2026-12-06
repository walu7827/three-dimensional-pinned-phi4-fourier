import SlabHeat3D.Read192MixedRows
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
local notation "Rows" => Matrix S J ℝ
local notation "Out" => J × (Fin k → J) × S
variable (sh : Fin 2 → Equiv.Perm (Site n M)) {e : MarkLayout (k+3) (k+1)} {r : Fin 2} {f : Fin (k+1)} {z : Fin (k+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr f)).val<3)
    (hz : z.val<3) (zm : z≠e (.inl r)) (zf : z≠e (.inr f))

theorem entry192 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → κ → ℝ} {D : ℝ} (hd : 0≤D) (h : ArrayOperatorBound A D) (i : ι) (j : κ) :
    |A i j|≤D := by
  have u := h (Pi.single j 1)
  simp [Pi.single_apply,mul_ite,ite_pow] at u
  have b := (single_le_sum (f:=fun i => (A i j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans u
  exact (sq_le_sq₀ (abs_nonneg _) hd).mp (by rwa [sq_abs])

/-- Keep the old mark at its initial time. The unmarked legs can be
propagated after the reading by contraction. -/
def rest192 (B : Mat) (e : MarkLayout (k+3) (k+1)) (r : Fin 2) (f : Fin (k+1))
    (z : Fin (k+3)) (X : ComplexSlots J (k+1)) (i : S) (y : J) (w : Fin k → J) :=
  attachLeg (initialReading B 0 i) (complexMomentumSlice X i) (otherLabels e r f z (y,w))

def mixedStack192 (sh : Sh) (B : Mat) (e : MarkLayout (k+3) (k+1)) (r : Fin 2)
    (f : Fin (k+1)) (z : Fin (k+3)) (X : ComplexSlots J (k+1)) (F : Mat) (L : Rows)
    (v : Out) :=
  stackedRead (fun x i => initialReading B 0 i x)
    (fun j => L (sh (r.succAbove 0) j)) (fun i j => F i (sh r j))
    (rest192 B e r f z X) v.1 v.2.1 v.2.2

def weightedRow192 (sh : Sh) (B : Mat) (e : MarkLayout (k+3) (k+1)) (r : Fin 2)
    (f : Fin (k+1)) (z : Fin (k+3)) (X : ComplexSlots J (k+1)) (F : Mat) (L : Rows)
    (i : S) (w : Fin k → J) (j : S) : ℂ :=
  (F i (sh r j):ℂ)*(∑ y,(L (sh (r.succAbove 0) j) y:ℂ)*rest192 B e r f z X i y w)

/-- Retain the weighted old contraction before summing over birth sites.
This is where the preceding layer's offset estimate enters. -/
theorem stack_front192 (X : ComplexSlots J (k+1)) (F : Mat) (L : Rows) :
    cMass (mixedStack192 sh U e r f z X F L)≤
      readingScale ν ^ 2*(∑ i,∑ w,∑ j,‖weightedRow192 sh U e r f z X F L i w j‖^2) := by
  unfold cMass
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁:=Fin k → J) (α₂:=S)]
  rw [sum_comm,sum_comm (f:=fun i w => ∑ j,‖weightedRow192 sh U e r f z X F L i w j‖^2),mul_sum]
  apply sum_le_sum; intro w _
  rw [sum_comm,sum_comm (s:=univ (α:=S)) (t:=univ (α:=S)),mul_sum]
  exact sum_le_sum fun j _ => array_bound_complex (front_synthesis p zero_le_one a s le_rfl)
    (fun i => weightedRow192 sh U e r f z X F L i w j)

include hm hf hz zm zf in
theorem rest_mass192 (X : ComplexSlots J (k+1)) :
    (∑ i,∑ w,∑ y,‖rest192 U e r f z X i y w‖^2)≤readingScale ν ^ 2*cMass X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slice_mass_le X) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum; intro i _
  rw [sum_comm]
  have b := other_labels_mass p zero_le_one a s hm hf hz zm zf le_rfl i (complexMomentumSlice X i)
  rw [propagate_zero] at b
  exact b

end
end SlabHeat3D.EulerSum
