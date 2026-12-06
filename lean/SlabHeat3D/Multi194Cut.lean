import SlabHeat3D.Multi194Chart
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

variable {k l d : ℕ}
local notation "X" => ComplexSlots J l
local notation "L" => Fin k ⊕ Fin l
local notation "S" => (Finset.univ : Finset L)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "V" => slabVolume n M

local notation "Mat" => Matrix I I ℝ
local notation "C" => forwardCost ν 1
open Fin.CommRing
def Reads194 (B : Mat) (K : X) (d : ℕ) (b : ℝ) : Prop :=
  ∀ (e : MarkLayout l d) (u : RelativeStep) (i j : Bool),
    cLength (test194 e (pick194 (shortChart B) i) (pick194 (shortChart B) j)
      (Equiv.refl _) (shift192 n M u) K)/Real.sqrt V≤b

theorem near_size194 (e : MarkLayout l d) (r : ℕ) (K : X) {b : ℝ} (bp : 0≤b)
    (read : Reads194 U K d b) :
    layerSize (near194 e r (chartAction194 U K))≤Real.sqrt (count194 r)*(C^d*b) := by
  have cp := zero_le_one.trans (forward_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  rw [layerSize,div_le_iff₀ vp,mul_assoc (Real.sqrt _),mul_assoc (C^d)]
  apply (sq_le_sq₀ (coeff_nonneg _) (by positivity)).mp
  rw [c_length_sq,mul_pow,Real.sq_sqrt (by positivity)]
  apply near_mass194
  intro u i j
  rw [←c_length_sq]
  exact pow_le_pow_left₀ (coeff_nonneg _) ((chart_trace194 p a s e u i j K).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ vp).mp (read e u i j)) (pow_nonneg cp _))) 2

def act194 (D : (Fin k → J) → (Fin l → J) → ℝ) (K : X) (x : Fin k → J) :=
  ∑ y,(D x y:ℂ)*K y

theorem act_size194 {D : (Fin k → J) → (Fin l → J) → ℝ} {c : ℝ} (cp : 0≤c)
    (hd : ArrayOperatorBound D c) (K : X) :
    layerSize (act194 D K)≤c*layerSize K := by
  unfold layerSize
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg cp (coeff_nonneg _))).mp
  rw [c_length_sq,mul_pow,c_length_sq]
  exact array_bound_complex hd K

variable {q : Finpartition (univ : Finset (Fin k ⊕ Fin l))}
    (hq : q ∈ crossingPartitions (leftLabels (Fin k) (Fin l)) univ)
    {B : Finset (Fin k ⊕ Fin l)} (hb : B ∈ q.parts)
include hq hb in
theorem cut194 (second : Bool) (e : MarkLayout l d)
    (marks : ∀ t,Sum.inr (e (.inl t)) ∈ B) (r : ℕ) (K : X) :
    let D := matrix194 p a s q second
    let c := power194 second ε*tailBudget194 ν q
    layerSize (act194 D K)≤c*layerSize (near194 e r K)+
      c*Real.exp (-rate194 ν (S).card*r)*layerSize K := by
  intro D c
  let i := e (.inl 0)
  let j := e (.inl 1)
  let T := fun x y => if (r:ℝ)≤distance194 i j y then D x y else 0
  have cp : 0≤c := mul_nonneg (power_pos194 a _) (budget_pos194 p q)
  have full : ArrayOperatorBound D c := by
    have z (y : Fin l → J) : 0≤distance194 i j y := slab_distance_nonneg _ _
    have t := schur194 (n:=n) (M:=M) p a s hq hb (marks 0) (marks 1) second 0
    have eq (x y) : (if 0≤distance194 i j y then D x y else 0)=D x y := if_pos (z y)
    change ArrayOperatorBound (fun x y => if 0≤distance194 i j y then D x y else 0) _ at t
    simp only [eq,mul_zero,Real.exp_zero,one_mul] at t
    exact t
  have far : ArrayOperatorBound T (c*Real.exp (-rate194 ν (S).card*r)) := by
    unfold c
    rw [mul_assoc,mul_comm (tailBudget194 _ _)]
    exact schur194 p a s hq hb (marks 0) (marks 1) second r
  have eq : act194 D K=act194 D (near194 e r K)+act194 T K := by
    funext x
    rw [Pi.add_apply,act194,act194,act194,←sum_add_distrib]
    apply sum_congr rfl; intro y _
    simp only [T,distance194,slabDistance,Nat.cast_le,near194,i,j]
    split_ifs <;> first | omega | simp
  rw [eq]
  refine le_trans ?_ (add_le_add (act_size194 cp full (near194 e r K))
    (act_size194 (mul_nonneg cp (Real.exp_pos _).le) far K))
  unfold layerSize
  rw [←add_div]
  exact div_le_div_of_nonneg_right (coeff_add _ _) (Real.sqrt_nonneg _)

end
end SlabHeat3D.EulerSum
