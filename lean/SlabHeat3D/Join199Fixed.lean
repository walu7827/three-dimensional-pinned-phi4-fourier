import SlabHeat3D.Join199Sum
import SlabHeat3D.Join199Integrable
import SlabHeat3D.Join199Down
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

variable (hl : 0<ℓ)

local notation "P₀" => retained200 (m:=m) p a g α δ B

/-- The full pairing [𝒱_L,S_η] from R22 (199). The same input, time
schedule and Gibbs source occur on both sides of (200). -/
def response199 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (L n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    paper199 p (a n) s B L η
      (halfSlots (totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l))
  else 0

local notation "V₀" => response199 (m:=m) p a g α δ B

include scale hd aspect hg hl in
theorem retained_limit199 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    ∀ᶠ L in atTop,(∀ᶠ n in atTop,Integrable (V₀ β l L n)) ∧
      Fades128 (fun n η => P₀ β l L n η-V₀ β l L n η) := by
  filter_upwards [retained200_small p a scale hd aspect g hg hl ha d hB β inv l zero_lt_one] with L t
  have i : ∀ᶠ n in atTop,Integrable (V₀ β l L n) := by
    filter_upwards [fourth_boards p a scale] with n q
    obtain ⟨s,hn⟩ := q
    change Integrable (fun η => V₀ β l L n η)
    simp only [response199,dif_pos s]
    exact paper_integrable199 p (a n) s B (fun η => x₀ n s β l η)
      (input199 p a g hl ha d hB β inv l s hn) hn (d.le.trans hB) L
  let f := fun j n η => if s : 3*ε n<ν^4 then
    discarded196 p (a n) s B η (j+1) (x₀ n s β l η) else 0
  let u := fun j n η => if s : 3*ε n<ν^4 then
    weightedGap199 p (a n) s B η j (x₀ n s β l η) else 0
  let v := fun j n η => if s : 3*ε n<ν^4 then
    downGap199 p (a n) s B η (x₀ n s β l η) (j+1) else 0
  obtain ⟨y,z⟩ := sum_limits199 (f:=f) (g:=fun j n η => u j n η+v j n η)
    (fun j => discard_integral196 p a scale hd aspect g hg ha d hB β l (j+1) (Nat.succ_pos _) hl inv)
    (fun j => (second_limit199 p a scale hd aspect g hg ha d hB β l j).add
      (down_limit199 p a scale hd aspect g hg ha d hB β l (j+1) (Nat.succ_pos _))) (L-1)
  let w := fun n η => (if s : 3*ε n<ν^4 then
      initialGap199 p (a n) s B η (x₀ n s β l η) else 0)+∑ j ∈ range (L-1),f j n η
  have h : Fades128 w := (initial_limit199 p a scale hd aspect g hg hl ha d hB β inv l).add y
  have r : Fades128 (fun n η => P₀ β l L n η-V₀ β l L n η-w n η) := by
    apply z.finish
    · filter_upwards [t,i,h.1] with n q b c
      exact (q.2.1.sub b).sub c
    filter_upwards [fourth_boards p a scale] with n q
    obtain ⟨s,hn⟩ := q
    intro η
    simp only [retained200,response199,w,f,u,v,dif_pos s]
    exact sum_eq199 p (a n) s B hn (d.le.trans hB) L η (x₀ n s β l η)
  exact ⟨i,(r.add h).congr (Eventually.of_forall fun _ _ => sub_add_cancel _ _)⟩

end
end SlabHeat3D.EulerSum
