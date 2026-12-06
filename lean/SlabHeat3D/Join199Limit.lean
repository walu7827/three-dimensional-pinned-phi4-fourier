import SlabHeat3D.Join199Dom
import SlabHeat3D.Join199Layer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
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

local notation "x₀" => fun n s β l η => halfSlots (F n (W n s) β l η)

/-- What is needed before restoring integrability of the full signed
difference. The bound may depend on the retained layer. -/
def Dominated199 (f : ℕ → ℝ → ℂ) : Prop :=
  (∀ η,Tendsto (fun n => f n η) atTop (𝓝 0)) ∧
  ∃ b : ℝ → ℝ,Integrable b ∧ ∀ᶠ n in atTop,∀ η,‖f n η‖≤b η

theorem Dominated199.add {f g : ℕ → ℝ → ℂ} (h : Dominated199 f) (v : Dominated199 g) :
    Dominated199 (fun n η => f n η+g n η) := by
  obtain ⟨a,b,i,u⟩ := h
  obtain ⟨c,d,j,w⟩ := v
  refine ⟨fun η => by simpa only [add_zero] using (a η).add (c η),
    fun η => b η+d η,i.add j,?_⟩
  filter_upwards [u,w] with n x y
  exact fun η => (norm_add_le _ _).trans (add_le_add (x η) (y η))

theorem Dominated199.finish {f g : ℕ → ℝ → ℂ} (h : Dominated199 f)
    (i : ∀ᶠ n in atTop,Integrable (g n)) (e : ∀ᶠ n in atTop,∀ η,g n η=f n η) :
    Fades128 g := by
  obtain ⟨z,b,ib,u⟩ := h
  refine integrate199 (e:=fun n η => ‖f n η‖) i
    (fun η => tendsto_zero_iff_norm_tendsto_zero.mp (z η)) ib ?_
  filter_upwards [u,e] with n w q
  exact fun η => ⟨(congrArg norm (q η)).le,w η⟩

theorem sum_limits199 {f g : ℕ → ℕ → ℝ → ℂ}
    (h : ∀ i,Fades128 (f i)) (v : ∀ i,Dominated199 (g i)) (L : ℕ) :
    Fades128 (fun n η => ∑ i ∈ range L,f i n η) ∧
      Dominated199 (fun n η => ∑ i ∈ range L,g i n η) := by
  induction L with
  | zero =>
    simp only [range_zero,sum_empty]
    exact ⟨⟨Eventually.of_forall fun _ => integrable_zero _ _ _,by simp⟩,
      fun _ => tendsto_const_nhds,fun _ => 0,integrable_zero _ _ _,by simp⟩
  | succ L ih =>
    simp only [sum_range_succ]
    exact ⟨ih.1.add (h L),ih.2.add (v L)⟩

include scale hd aspect hg in
theorem second_limit199 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (i : ℕ) :
    Dominated199 (fun n η => if s : 3*ε n<ν^4 then
      weightedGap199 p (a n) s B η i (x₀ n s β l η) else 0) := by
  obtain ⟨b,ib,u⟩ := second_bound199 p a scale hd aspect g hg ha d hB β l i
  constructor
  · intro η
    apply Metric.tendsto_nhds.mpr
    intro r hr
    let t := r/(abs (b η)+1)
    have tp : 0<t := by unfold t; positivity
    have lt : t*b η<r := (mul_lt_mul_of_pos_left
      (show b η<abs (b η)+1 by linarith [le_abs_self (b η)]) tp).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    filter_upwards [u t tp,fourth_boards p a scale] with n h q
    rw [dist_zero_right,dif_pos q.1]
    exact (h q.1 η).trans_lt lt
  refine ⟨b,ib,?_⟩
  filter_upwards [u 1 zero_lt_one,fourth_boards p a scale] with n h q
  intro η
  rw [dif_pos q.1]
  simpa only [one_mul] using h q.1 η

end
end SlabHeat3D.EulerSum
