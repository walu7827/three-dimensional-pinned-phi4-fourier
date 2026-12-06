import SlabHeat3D.New218Clock
import SlabHeat3D.New218Tails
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
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "Y" => ComplexSlots J (k+3)
local notation "Pm" => Equiv.Perm (Fin (k+3))
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
open scoped ContDiff Interval
local notation "N" => (n:ℝ)

variable {B : ℝ}

def ray218 (U : Mat) (A : G) (d : ℝ) (σ : Pm) (e : LegPair (k+3)) (x : ℝ → X)
    (t r : ℝ) : Y :=
  Real.exp (-d*t/n) • leg218 U σ e
    (born218 U (NormedSpace.exp (t • A)) k (x (r-t/n)))

open private ordered218 from SlabHeat3D.Old218Piece

theorem ray_cont218 (U : Mat) (A : G) (d : ℝ) (σ : Pm) (e : LegPair (k+3))
    {x : ℝ → X} (cx : Continuous x) :
    Continuous (Function.uncurry (ray218 U A d σ e x)) := by
  let z := fun b : ℝ × ℝ => rawRise U⁻¹ (symSlots (x (b.2-b.1/n)))
  have cz : Continuous z := by
    exact (ordered218 U k).continuous.comp (cx.comp (by fun_prop : Continuous (fun b : ℝ × ℝ => b.2-b.1/n)))
  have g (i j : J) : Continuous (fun b : ℝ × ℝ => NormedSpace.exp (b.1 • A) i j) :=
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous).comp
      ((exp_cont215 A).comp continuous_fst)
  have c : Continuous (fun b : ℝ × ℝ => tensor214 (NormedSpace.exp (b.1 • A)) (z b)) := by
    apply continuous_pi; intro u
    exact continuous_finset_sum _ fun v _ =>
      (Complex.continuous_ofReal.comp (continuous_finset_prod _ fun i _ => g (u i) (v i))).mul
        ((continuous_apply v).comp cz)
  exact (show Continuous (fun b : ℝ × ℝ => Real.exp (-d*b.1/n)) by fun_prop).smul
    ((leg218 U σ e).continuous.comp c)

theorem ray_clock218 (hn : 0<n) (B : ℝ) (A : G) (d : ℝ) (σ : Pm) (e : LegPair (k+3))
    (x : ℝ → X) (t : ℝ) :
    read218 p a s B (ray218 W A d σ e x t)=Real.exp (-d*t/n) •
      read218 p a s B (leg218 W σ e ∘ born218 W (NormedSpace.exp (t • A)) k ∘
        (fun r => x (r-t/n))) :=
  read_smul218 p a s hn B _ _

variable {l : ℕ} (P Q : RealPoly211) (K : ℕ) (H : SlotLevel n M l 0)
local notation "A" => drift214 W ε P Q

/-- Exact rectangular integral. Beyond nr the translated state vanishes,
so the physical moving upper endpoint can be replaced by Bn. -/
theorem piece_clock218 (hn : 0<n) (hb : 0≤B) {w : ℝ → ℂ} (cw : Continuous w)
    (sw : tsupport w ⊆ Ioo 0 B) (i : ℕ)
    (σ : Equiv.Perm (Fin (2*(l+i)+3+3))) (e : LegPair (2*(l+i)+3+3)) :
    read218 p a s B (leg218 W σ e ∘ piece218 W ε P Q K H w i)=
      ∫ t in Icc (0:ℝ) (B*n),read218 p a s B
        (ray218 W A (damping214 l K (i+1)) σ e (state214 W ε P Q K H w i) t) := by
  let x := state214 W ε P Q K H w i
  let d := damping214 l K (i+1)
  let f := ray218 W A d σ e x
  have c := state_cont214 W ε P Q K H cw i
  rw [←clock_swap218 p a s hn hb (ray_cont218 W A d σ e c)]
  have eq (r : ℝ) (hr : r ∈ Icc (0:ℝ) B) :
      leg218 W σ e (piece218 W ε P Q K H w i r)=∫ t in Icc (0:ℝ) (B*n),f t r := by
    rw [piece_integral218 W ε P Q K H w hn i hr.1]
    let y := fun t : ℝ => Real.exp (-d*t/n) •
      tensor214 (NormedSpace.exp (t • A)) (rawRise W⁻¹ (symSlots (x (r-t/n))))
    have cy : Continuous y := Continuous.smul (by fun_prop)
      (tensor_cont215 A (raw_cont215 W⁻¹ (symMap215.continuous.comp (c.comp (by fun_prop)))))
    have j : Integrable y (volume.restrict (Icc (0:ℝ) (N*r))) :=
      cy.continuousOn.integrableOn_compact isCompact_Icc
    refine ((leg218 W σ e).integral_comp_comm j).symm.trans ?_
    have eq' : (fun t => leg218 W σ e (y t))=fun t => f t r :=
      funext fun t => map_smul (leg218 W σ e) (Real.exp (-d*t/n)) _
    rw [eq']
    have np : 0<N := by positivity
    have rb : N*r≤B*n := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left hr.2 np.le
    symm
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc
      (Icc_subset_Icc le_rfl rb) ?_
    intro t ht
    have past : r-t/n≤0 := sub_nonpos.mpr ((le_div_iff₀ np).mpr (by
      rw [mul_comm]; exact le_of_not_ge fun u => ht.2 ⟨ht.1.1,u⟩))
    unfold f ray218 x
    rw [past_zero214 W ε P Q K H w sw i past,map_zero,map_zero,smul_zero]
  unfold read218 slabRead
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hb] at hr
  simp only [Function.comp_apply,eq r hr]
  rfl

end
end SlabHeat3D.EulerSum
