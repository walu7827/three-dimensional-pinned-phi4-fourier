import SlabHeat3D.Down220Physical
import SlabHeat3D.Slice194Result
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable (ez : Tendsto ε atTop (𝓝 0)) (k : ℕ) {D t : ℝ}
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Xₙ" => fun n => ComplexSlots (Jₙ n) (k+3)

/-- Precisely the two bounds from (215) at zero delay, with one
common bound for the fixed layer. -/
def separated220 {n M j : ℕ} [NeZero M] (U : Matrix (Site n M) (Site n M) ℝ)
    (D : ℝ) (x : ComplexSlots (SlabCoord (Site n M)) j) :=
  layerSize x≤D ∧ reads215 U 0 x D

theorem tune220 (c : ℝ) (tp : 0<t) : ∃ u : ℝ,0<u ∧ c*u≤t := by
  refine ⟨t/(|c|+1),by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (lt_add_one _).le)
    (by positivity : 0≤t/(|c|+1))).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem tiny220 (ez : Tendsto ε atTop (𝓝 0)) (c : ℝ) :
    ∀ᶠ n in atTop,ε n*c≤1/10 :=
  (ez.mul_const c).eventually_le_const (by norm_num)

/-- R22 separation after a drift on a marked or free leg. The threshold
is common to every input satisfying (215), including time derivatives. -/
theorem reads_same220 (dp : 0≤D)
    (A : ∀ n : ℕ,3*ε n<ν^4 → Matrix (Jₙ n) (Jₙ n) ℝ) (ha : Local194 A)
    (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x : Xₙ n,separated220 (W n s) D x →
      ∀ h : Fin (k+3),∀ e : MarkLayout (k+3) (k+1),
        ∀ (u v : Equiv.Perm (Iₙ n)) (i c : Bool),
        let read := fun y => cLength (test194 e (pick194 (A n s) i) (pick194 (A n s) c) u v y)/
          Real.sqrt (slabVolume n (m n))
        read x≤t ∧ read (driftLeg (W n s) h x)≤t := by
  let L := fun n s => (energyDriftMatrix (W n s))ᵀ
  have hl : Local194 L := drift194 p a
  obtain ⟨C,cp,hc⟩ := hl.1
  obtain ⟨b,bp,bq⟩ := tune220 D tp
  obtain ⟨r,rp,rq⟩ := tune220 (C+1) bp
  have le : r≤b := by nlinarith only [rq,mul_nonneg cp rp.le]
  filter_upwards [eventually_gt_atTop 0,hc,transfer194 p a ha ha rp,
    transfer194 p a (product194 ha hl) ha bp,transfer194 p a ha (product194 ha hl) bp]
    with n hn bound both left right
  intro s x hx h e u v i c
  have read : ∀ u v i c,size193 ![u,v] (W n s) 0 e ![i,c] x≤(Real.sqrt n)⁻¹*D := by
    intro u v i c
    rw [le_inv_mul_iff₀ (by positivity)]
    exact hx.2 e _ _
  have y := both s e x D dp hx.1 read u v i c
  have z : b*D≤t := (mul_comm b D).le.trans bq
  refine ⟨y.trans ((mul_le_mul_of_nonneg_right le dp).trans z),le_trans ?_ z⟩
  change cLength (test194 e _ _ u v (leg194 (L n s) h x))/_≤_
  obtain ⟨q,rfl⟩ := e.surjective h
  cases q with
  | inl f =>
    rcases (show f=0 ∨ f=1 by omega) with rfl | rfl
    · rw [first194]
      exact left s e x D dp hx.1 read u v i c
    · rw [last194]
      exact right s e x D dp hx.1 read u v i c
  | inr f =>
    refine (div_le_div_of_nonneg_right (free194 _ _ _ _ _ _ _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul (bound s) y (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _)) cp).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [rq,rp]) dp

theorem selected_small220 (dp : 0≤D) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s,∀ x : Xₙ n,separated220 (W n s) D x →
      layerSize (selectedDrift (W n s) (W n s)⁻¹ x)≤t := by
  obtain ⟨u,up,pay⟩ := tune220 (((k+3:ℕ):ℝ)^2*(1+1/ν)^2*2) tp
  filter_upwards [reads_same220 p a k dp _ (inverse194 (m:=m) p a) up] with n h
  intro s x hx
  refine (selected194 (k:=k+2) p (a n) s x up.le
    (fun i e => displaced194 (W n s) e (driftLeg (W n s) i x) (fun v w b c => (h s x hx i e v w b c).2) _ _)).trans ?_
  exact le_trans (le_of_eq (by ring)) pay

end
end SlabHeat3D.EulerSum
