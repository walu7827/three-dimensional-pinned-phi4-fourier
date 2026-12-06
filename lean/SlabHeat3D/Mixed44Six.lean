import SlabHeat3D.Mixed44Tail
import SlabHeat3D.Return44CrossLimit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Vol" => slabVolume n M

/-- All six single contractions used in the variance bound (103).
Take the norm before adding, so no symmetry of the ordered tensor is
assumed and no cancellation between different labels is required. -/
def sixTraces44 (D : J → J → ℂ) (Y : ComplexSlots J 4) :=
  let c := fun u v => (Real.sqrt Vol)⁻¹*cLength (crossTrace44 D u v Y)
  c false false+c false true+c true false+c true true+
    size44 (sameTrace44 D false Y)+size44 (sameTrace44 D true Y)

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

def SixTail44 (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) : Prop :=
  (∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η L : ℝ,0≤L →
    sixTraces44 (delta44 (W n s) ν (ε n))
      (long44 (W n s) (F n (W n s) (η/n)) L (B*n) (η/n))≤C) ∧
  ∀ η L : ℝ,0≤L → Tendsto (fun n => if s : 3*ε n<ν^4 then
    sixTraces44 (delta44 (W n s) ν (ε n))
      (long44 (W n s) (F n (W n s) (η/n)) L (B*n) (η/n))
    else 0) atTop (𝓝 0)

include scale
theorem mixed44_six {B : ℝ} {F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n}
    (x : CrossTail44 p a B F) (y : PositionTail44 p a B F) (z : RemainingTail44 p a B F) :
    SixTail44 p a B F := by
  obtain ⟨⟨D,d,u⟩,r⟩ := x
  obtain ⟨⟨H,h,v⟩,t⟩ := y
  obtain ⟨⟨K,k,w⟩,q⟩ := z
  have g := gap_cost44_nonneg p
  constructor
  · let C := D*13*gapCost44 ν
    have c : 0≤C := by unfold C; positivity
    refine ⟨C+C+C+C+H+K,by positivity,?_⟩
    have e := ((flight_coupling_limits a scale).1.pow 2).eventually_lt_const
      (show (0:ℝ)^2<1 by norm_num)
    filter_upwards [u,v,w,e] with n a₁ a₂ a₃ small
    obtain ⟨s,b⟩ := a₁
    obtain ⟨_,f⟩ := a₂
    obtain ⟨_,j⟩ := a₃
    refine ⟨s,fun η L l => ?_⟩
    have m₁ : (1+L)^(-((1:ℝ)/13))≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have m₂ : D*(13*(1+L)^(-((1:ℝ)/13)))*gapCost44 ν*ε n^2≤C := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left m₁ (by norm_num : (0:ℝ)≤13)) d) g) small.le
        (sq_nonneg _) (by positivity)).trans_eq ?_
      simp only [mul_one,C]
    have p₁ (i j) := ((b η L l).2.1 i j).trans m₂
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (p₁ false false) (p₁ false true)) (p₁ true false)) (p₁ true true)) (f η L l)) (j η L l)
  intro η L l
  have o := r η L l
  have e := (((((o false false).add (o false true)).add (o true false)).add (o true true)).add
    (t η L l)).add (q η L l)
  simp only [add_zero] at e
  apply e.congr'
  filter_upwards with n
  by_cases s : 3*ε n<ν^4
  · simp only [dif_pos s]
    rfl
  · simp only [dif_neg s,add_zero]

variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include hd aspect

theorem r14_125_face (hb : 0<B) (hl : 0<ℓ) :
    SixTail44 (m:=m) p a B (fun _ V ξ => Matrix.of (faceHessian V ξ)) :=
  mixed44_six p a scale (r14_125_cross_face p a scale hd aspect hb)
    (r14_125_position_face p a scale hd aspect hb hl)
    (r14_125_remaining_face p a scale hd aspect hb hl)

theorem r14_125_packet (hb : 0<B) (hl : 0<ℓ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    SixTail44 (m:=m) p a B (fun n V ξ => Matrix.of
      (bulkHessian V (packetHessian (wrappedWindow g n) f) B ξ)) :=
  mixed44_six p a scale (r14_125_cross_packet p a scale hd aspect hb g hg f hf)
    (r14_125_position_packet p a scale hd aspect hb hl g hg f hf)
    (r14_125_remaining_packet p a scale hd aspect hb hl g hg f hf)

end
end SlabHeat3D.EulerSum
