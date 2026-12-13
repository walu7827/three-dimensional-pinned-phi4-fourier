import SlabHeat3D.Return227Bound
import SlabHeat3D.Return227Linear
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable (hl : 0<ℓ) {α δ : ℝ}

local notation "Q₀" => fun n => SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ
def retained227 (B : ℝ) (F : ∀ n,3*ε n<ν^4 → ℝ → Q₀ n) (L n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then paper210 p (a n) s B L η (halfSlots (F n s η)) else 0

include scale hd aspect hg hl in
/-- Both readings at the same original layer. The bound for the second
uses the full sum on all j_l tensor slots. -/
theorem layer227 (hb : 0<B) (u : FixedProduct (ℓ*B)) (j : ℕ)
    (F : ∀ n,3*ε n<ν^4 → ℝ → Q₀ n) (hf : ∀ n s η, F n s η = faceHessian (W n s) (η/n) ∨
      F n s η = productInput (W n s) (wrappedWindow g n) B η u) :
    Small227 (fun n η => if s : 3*ε n<ν^4 then
      bracket196 p (a n) s B η
        (phaseV211 (W n s) B (η/n) (halfSlots (F n s η)) j) else 0) ∧
    Small227 (fun n η => if s : 3*ε n<ν^4 then
      bracket196 p (a n) s B η
        (slots203 (slabV195 (W n s) B (η/n) (halfSlots (F n s η)) j).val (D206 ν)) else 0) := by
  obtain ⟨b,L,bp,lp,q⟩ := inputs211 p a scale hd aspect hb g hg u j
  obtain ⟨C,cp,r⟩ := symbol_bound206 (diagonal_cont206 p) (diagonal_real206 p)
  refine ⟨⟨⟨L*b,?_⟩,?_⟩,⟨⟨L*(((layerPred j+3:ℕ):ℝ)*(C*b)),?_⟩,?_⟩⟩
  · filter_upwards [q] with n h η
    obtain ⟨s,y⟩ := h
    rw [dif_pos s]
    exact ((y η).1 _).1.trans
      (mul_le_mul_of_nonneg_left ((y η).2 _ (hf n s η) _ (Or.inr rfl)).1 lp)
  · intro η
    apply Metric.tendsto_nhds.mpr
    intro t ht
    filter_upwards [physical211 p a scale hd aspect hl hb g hg u j η t ht] with n v
    obtain ⟨s,y⟩ := v
    rw [dif_pos s,dist_zero_right]
    exact (y _ (hf n s η) _ (Or.inr rfl)).1
  · filter_upwards [q] with n h η
    obtain ⟨s,y⟩ := h
    rw [dif_pos s]
    refine ((y η).1 _).1.trans (mul_le_mul_of_nonneg_left
      ((slots_size219 _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) lp)
    exact mul_le_mul (r n (m n)) ((y η).2 _ (hf n s η) _ (Or.inl rfl)).1 (layer_size_nonneg _) cp
  · intro η
    apply Metric.tendsto_nhds.mpr
    intro t ht
    filter_upwards [physical211 p a scale hd aspect hl hb g hg u j η t ht] with n v
    obtain ⟨s,y⟩ := v
    rw [dif_pos s,dist_zero_right]
    exact (y _ (hf n s η) _ (Or.inl rfl)).2

include scale hd aspect hg hl in
/-- Restore exactly the two coefficients in (210), then sum at fixed L. -/
theorem single227 (hb : 0<B) (u : FixedProduct (ℓ*B)) (L : ℕ)
    (F : ∀ n,3*ε n<ν^4 → ℝ → Q₀ n) (hf : ∀ n s η, F n s η = faceHessian (W n s) (η/n) ∨
      F n s η = productInput (W n s) (wrappedWindow g n) B η u) :
    Small227 (retained227 (m:=m) p a B F L) := by
  let A := fun (i n : ℕ) (η : ℝ) => if s : 3*ε n<ν^4 then
    bracket196 p (a n) s B η (phaseV211 (W n s) B (η/n) (halfSlots (F n s η)) (i+1)) else 0
  let D₀ := fun (j n : ℕ) (η : ℝ) => if s : 3*ε n<ν^4 then
    bracket196 p (a n) s B η
      (slots203 (slabV195 (W n s) B (η/n) (halfSlots (F n s η)) j).val (D206 ν)) else 0
  let q := fun (i n : ℕ) => (ε n*Real.sqrt n)^i*Real.exp (windowExponent i)
  let r := fun (i n : ℕ) => (ε n*Real.sqrt n)^(i+1)
  have h (i) := layer227 p a scale hd aspect g hg hl hb u i F hf
  have y : Small227 (fun n η => (∑ i ∈ range (L-1),(q i n:ℂ)*A i n η)+
      ∑ i ∈ range L,(r i n:ℂ)*D₀ i n η) := by
    apply Small227.add
    · refine Small227.sum (fun i n η => (q i n:ℂ)*A i n η) (fun i => ?_) _
      obtain ⟨K,v⟩ := weights_bound211 a scale i
      exact ((h (i+1)).1.scale (w:=q i) (v.mono fun _ x => x.1))
    · refine Small227.sum (fun i n η => (r i n:ℂ)*D₀ i n η) (fun i => ?_) _
      obtain ⟨K,v⟩ := weights_bound211 a scale i
      exact ((h i).2.scale (w:=r i) (v.mono fun _ x => x.2))
  have e : ∀ᶠ n in atTop,∀ η,
      (∑ i ∈ range (L-1),(q i n:ℂ)*A i n η)+(∑ i ∈ range L,(r i n:ℂ)*D₀ i n η)=
      retained227 (m:=m) p a B F L n η := by
    filter_upwards [fourth_boards p a scale] with n v η
    obtain ⟨s,hn⟩ := v
    simp only [A,D₀,q,r,retained227,dif_pos s,paper210,mean_eq211 p (a n) s hn hb.le,
      diagonal_eq211 p (a n) s hn hb.le]
  obtain ⟨K,b⟩ := y.1
  refine ⟨⟨K,?_⟩,fun η => (y.2 η).congr' (e.mono fun _ w => w η)⟩
  filter_upwards [e,b] with n v w η
  rw [←v η]
  exact w η

end
end SlabHeat3D.EulerSum
