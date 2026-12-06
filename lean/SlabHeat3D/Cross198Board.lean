import SlabHeat3D.Cross198Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

local notation "R₀" => fun n => growingWindows B n
local notation "w" => fun n η => paperWeights (R₀ n) (fun _ => 1) (η/n)

local notation "P" => fun k : ℕ => Real.exp (chartExponent ν 1 (variationExponent ν 1)*((k:ℝ)+1)^2)
local notation "A₆" => (P 6+2*P 5*P 6)*Real.sqrt (Nat.factorial 6:ℝ)
local notation "B₆" => 2*P 6*Real.sqrt (Nat.factorial 6:ℝ)
local notation "A₄" => Real.sqrt (Nat.factorial 4:ℝ)
local notation "B₄" => Real.exp (gradeExponent ν 1*(((4:ℕ):ℝ)+1)^2)
local notation "G" => Real.exp ((max 0 (degreeExponent ν 1))*(((4:ℕ):ℝ)+1)^4)

include a scale in
theorem coupling198 : Tendsto ε atTop (𝓝 0) := by
  obtain ⟨H,_,size⟩ := board190_scale a scale
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (a n),?_⟩
  intro b hb
  filter_upwards [size,growing_coupling_small (half_pos hb) H] with n z h
  exact (h _ z).trans_lt (half_lt_self hb)

include scale hd aspect hg in
theorem quadratic198 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η : ℝ,
        let V := W n s
        let x := halfSlots (F n V β l η)
        ε n*layerSize (nextLayerX V (R₀ n) (w n η) x 1)≤b η := by
  obtain ⟨H,hp,size⟩ := board190_scale a scale
  obtain ⟨b,i,h⟩ := r22_191_size p a scale hd aspect g hg ha d hB β l 1
  have hp' : 0≤H := zero_le_one.trans hp
  refine ⟨fun η => H*((Fintype.card (Path191 2):ℝ)*‖b η‖),
    (i.norm.const_mul _).const_mul _,fun η => by positivity,?_⟩
  filter_upwards [size,h,eventually_gt_atTop 0] with n z bound hn
  intro s η
  let V := W n s
  let x := halfSlots (F n V β l η)
  have u (t) : layerSize (u191 V B (η/n) x 1 t)≤‖b η‖ :=
    (le_add_of_nonneg_right (layer_size_nonneg _)).trans
      ((bound s η t).trans (le_abs_self _))
  exact (mul_le_mul_of_nonneg_left (birth_size198 V B (η/n) x hn u) (a n)).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right z (by positivity))

variable (ν) in
def budget198 (q d : ℝ) :=
  let r := A₆*q+A₄*d
  2*(2*r+B₄*(B₆*q+r))

theorem budget_mono198 {ν q d u v : ℝ} (a : q≤u) (b : d≤v) :
    budget198 ν q d≤budget198 ν u v := by
  unfold budget198
  dsimp only
  gcongr

variable (ν) in
include a scale in
theorem small198 :
    ∀ᶠ n in atTop,ε n*P 5≤1/2 ∧ ε n≤1 ∧ ε n*G≤1/10 := by
  have e := coupling198 a scale
  have h := e.mul_const (P 5)
  have j := e.mul_const G
  rw [zero_mul] at h j
  exact (h.eventually_le_const (by norm_num : (0:ℝ)<1/2)).and
    ((e.eventually_le_const zero_lt_one).and (j.eventually_le_const (by norm_num : (0:ℝ)<1/10)))

include scale in
theorem board198 :
    ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ η : ℝ,
      ∀ x : ComplexSlots (SlabCoord (Site n (m n))) 2,
      let V := W n s
      let K := nextLayerX V (R₀ n) (w n η) x 1
      let H := action197 V 0 false (layerY V (R₀ n) (w n η) x 1)
      Real.sqrt (testPower ν 1 (ε n)
        (energyAppellTensor V (gibbs n (m n) ν 1 (ε n)) K-
          physicalGrade p zero_le_one (a n) V K-
          (6*(ε n:ℂ)) • physicalGrade p zero_le_one (a n) V H))≤
        budget198 ν (ε n^2*layerSize K)
          (layerSize ((-120*(ε n:ℂ)) • return197 V false (Equiv.refl _) K-(6*(ε n:ℂ)) • H)) := by
  filter_upwards [small198 (ν:=ν) a scale] with n h
  intro s η x
  dsimp only
  have e := estimate198 p zero_le_one (a n) s h.1 h.2.1 h.2.2 _
    (next_layer_symmetric (W n s) (R₀ n) (w n η) x 1) _
    (position_sym198 (W n s) B (η/n) x (6*(ε n:ℂ)))
  have sm := map_smul (physicalGradeMap p zero_le_one (a n) (W n s) (k:=3))
    (6*(ε n:ℂ)) (action197 (W n s) 0 false (layerY (W n s) (R₀ n) (w n η) x 1))
  change physicalGrade p zero_le_one (a n) (W n s) ((6*(ε n:ℂ)) •
    action197 (W n s) 0 false (layerY (W n s) (R₀ n) (w n η) x 1))=_ at sm
  dsimp only at e
  erw [sm] at e
  exact e

end
end SlabHeat3D.EulerSum
