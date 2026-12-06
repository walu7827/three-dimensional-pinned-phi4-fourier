import SlabHeat3D.Macro190Total
import SlabHeat3D.Macro190Rescale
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

variable (hl : 0<ℓ) {α δ : ℝ}
local notation "N₀" => fun n : ℕ => (ε n:ℂ)^2*((n:ℂ)+1)

/-- R21 (188) for the already integrated signed density. The same
short-interval error pays for replacing its complex time integral. -/
def Macro188 (B : ℝ) (j : ℕ → ℝ → ℂ) : Prop :=
  ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n in atTop,
      let v := macroLong n (j n)
      let r := fun x : ℝ => (n:ℂ)*j n ((n:ℝ)*x)-v x
      MemLp v 2 (volume.restrict (Icc 0 B)) ∧
      (∫ x in Icc 0 B,‖v x‖^2)≤C^2 ∧
      IntegrableOn r (Icc 0 B) ∧ (∫ x in Icc 0 B,‖r x‖)≤e n ∧
      ‖(∫ t in Icc 0 (B*n),j n t)-(∫ x in Icc 0 B,v x)‖≤e n

def time190 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) :=
  if s : 3*ε n<ν^4 then
    time148 p (a n) s (B*n) (fun η =>
      totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l)
  else 0

include scale hd aspect hg hl in
theorem r21_188 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    Macro188 B (time190 (m:=m) p a g α δ B β l) := by
  obtain ⟨C,cp,e,z,h⟩ := total190 p a scale hd aspect g hg hl ha d hB β inv l
  refine ⟨C,cp,e,z,?_⟩
  filter_upwards [h,fourth_boards p a scale] with n b t
  have q := (b.2 t.1).time
  obtain ⟨_,v,k,i,r,_⟩ := time_bounds_rescale (d.trans_le hB) t.2 b.1 cp q
  simp only [time190,dif_pos t.1]
  exact ⟨v,k,i,r,integral190_error (d.trans_le hB) t.2 b.1 cp q⟩

include a scale in
theorem prefactor190 {j : ℕ → ℝ → ℂ} (h : Macro188 B j) :
    Tendsto (fun n => ‖N₀ n*((∫ t in Icc 0 (B*n),j n t)-
      (∫ x in Icc 0 B,macroLong n (j n) x))‖) atTop (𝓝 0) := by
  obtain ⟨_,_,_,z,r⟩ := h
  have t := (prefactor128 a scale).norm.mul z
  rw [mul_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [r] with n k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left k.2.2.2.2 (norm_nonneg _)

end
end SlabHeat3D.EulerSum
