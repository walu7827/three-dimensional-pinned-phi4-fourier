import SlabHeat3D.Ret218Adjoint
import SlabHeat3D.Ret218Matrix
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
local notation "X" => ComplexSlots J (k+1)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)

open private integral_size203 from SlabHeat3D.Local203Integral
open private split218 major218 from SlabHeat3D.Triple218Cut

/-- The matrix inside the factor six in R24 §5, with the full cutoff. -/
def baseReturn218 (V : Mat) (B : ℝ) :=
  ∫ t in Icc (0:ℝ) ((2*B+1)*n),returnMatrix203 V t

/-- R24, immediately before (218). -/
def ret218 (V : Mat) (B : ℝ) := (6:ℝ) • baseReturn218 V B

def gapReturn218 (ν L b C T e : ℝ) (j N : ℕ) :=
  T*(moveCost218 ν L b j*(e^2*T)+((j+1:ℕ):ℝ)*(C*(error202 N 0 T*b)))+
    ((j+1:ℕ):ℝ)*(C*b)*(13*delay193 T)

private theorem small_integral218 {T D : ℝ} (tp : 0≤T) {f : ℝ → X} (cf : Continuous f)
    (h : ∀ t ∈ Icc (0:ℝ) T,layerSize (f t)≤D) :
    layerSize (∫ t in Ioc (0:ℝ) T,f t)≤T*D := by
  have v : (∫ _ in Ioc (0:ℝ) T,D)=T*D := by
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left tp,smul_eq_mul]
  rw [←v]
  exact integral_size203 cf.integrableOn_Ioc (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => h t ⟨ht.1.le,ht.2⟩)

theorem fixed_return218 {B T L C b : ℝ} (tp : 0≤T) (win : T≤(2*B+1)*n)
    (short : ε^2*T≤1) (lp : 0≤L) (op : ‖F‖≤L) (cp : 0≤C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((2*B+1)*n),‖kernel197 W t true‖≤C*markDecay t)
    (x : X) (sym : x ∈ symmetricTensors J (k+1)) (hx : tensorEstimate201 W 0 x b) :
    layerSize (fixed218 W ε P Q T x-slots203 x (baseReturn218 W B))≤
      gapReturn218 ν L b C T ε k n := by
  let R := (2*B+1)*n
  let L₀ := (slots203 x).toContinuousLinearMap
  let f := fun t => newAction218 W (U t) x
  let g := fun t => L₀ (returnMatrix203 W t)
  have cf : Continuous f := new_cont218 W A continuous_const
  have cg : Continuous g := L₀.continuous.comp (return_cont203 W)
  have bp := (layer_size_nonneg _).trans hx.1
  have ep : 0≤error202 n 0 T := by unfold error202; positivity
  have sh := small_integral218 (D:=moveCost218 ν L b k*(ε^2*T)+
      ((k+1:ℕ):ℝ)*(C*(error202 n 0 T*b))) tp (cf.sub cg) (by
    intro t ht
    have m : markDecay t≤1 := by simpa [markDecay] using mark_decay_anti le_rfl ht.1
    have d := (decay t ⟨ht.1,ht.2.trans win⟩).trans (mul_le_of_le_one_right cp m)
    rw [show f t-g t=(f t-action197 W t true x)+(action197 W t true x-g t) by abel]
    exact (add_size202 _ _).trans (add_le_add (matrix_point218 p a s P Q ht short lp op x hx.1 sym)
      ((adjoint_point218 p a s ht x hx).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right d (mul_nonneg ep bp)) (Nat.cast_nonneg _)))))
  have late := major218 (v:=R) (C:=((k+1:ℕ):ℝ)*(C*b)) tp cg (fun t ht =>
    adjoint_tail218 p a s (tp.trans ht.1.le) x hx.1 (decay t ⟨tp.trans ht.1.le,ht.2⟩))
  change layerSize ((∫ t in Icc (0:ℝ) T,f t)-L₀ (∫ t in Icc (0:ℝ) R,returnMatrix203 W t))≤_
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←L₀.integral_comp_comm (return_cont203 W).integrableOn_Ioc,split218 tp win cg,
    ←sub_sub,←integral_sub cf.integrableOn_Ioc cg.integrableOn_Ioc]
  exact (sub201 _ _).trans (add_le_add sh (late.trans
    (mul_le_mul_of_nonneg_left (return_mark_tail tp) (by positivity))))

end
end SlabHeat3D.EulerSum
