import SlabHeat3D.Macro190Middle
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
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

/-- The first pairing of R22 (200) and R23 (210), with the original
combined frequency input and the entire first interval. -/
def source190 (α δ B : ℝ) (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ))
    (l : List (FixedProduct (ℓ*B))) (n : ℕ) (η : ℝ) :=
  if s : 3*ε n<ν^4 then
    let A := totalInput (W n s) (wrappedWindow g n) (α*ε n^2) δ B η β l
    appellStart p zero_le_one (a n) (η/n) s (growingWindows B n)
      (fun _ => 1) (halfSlots A) (B*n)
  else 0

include scale hl in
theorem source190_exact (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    ∀ᶠ n in atTop,Integrable (source190 (m:=m) p a g α δ B β l n) ∧
      (∫ η,source190 (m:=m) p a g α δ B β l n η)=
        ∫ t in Icc 0 (B*n),time190 (m:=m) p a g α δ B β l n t := by
  have hb := d.le.trans hB
  filter_upwards [fourth_boards p a scale] with n h
  obtain ⟨s,hn⟩ := h
  let A := F n (W n s) β l
  have late (v) : LatePhaseZero (fun _ => 1) n (B*n) (fun η => halfSlots (A η) v) :=
    (input152_late p (a n) s hn hl (mul_nonneg ha.le (sq_nonneg _)) d hB
      (wrappedWindow g n) β inv l (v 0) (v 1)).scale (1/2)
  obtain ⟨i,_,e⟩ := time_density_identity p zero_le_one (a n) hn s (fun _ => 1)
    (fun η => halfSlots (A η)) (by positivity : 0≤B*n) late (memLp_const (1:ℂ))
  have eq : source190 (m:=m) p a g α δ B β l n=
      densityFrequency p zero_le_one (a n) s (B*n) (fun _ => 1) (fun _ => 1)
        (fun η => halfSlots (A η)) := by
    funext η
    rw [source190,dif_pos s,densityFrequency]
    dsimp only
    rw [one_mul]
    rfl
  rw [eq,time190,dif_pos s]
  refine ⟨i,?_⟩
  simp only [one_mul] at e
  exact e

include scale hd aspect hg hl in
/-- The mass in (190) and the full signed frequency pairing have the
same limit whenever either converges. Their difference vanishes for
each fixed list, before taking the layer and list limits. -/
theorem source190_mass (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    Tendsto (fun n => (∫ η,source190 (m:=m) p a g α δ B β l n η)-
      (∫ x in Icc 0 B,macroLong n (time190 (m:=m) p a g α δ B β l n) x))
      atTop (𝓝 0) := by
  obtain ⟨_,_,_,z,r⟩ := r21_188 p a scale hd aspect g hg hl ha d hB β inv l
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [r,source190_exact (m:=m) p a scale g hl ha d hB β inv l] with n h k
  rw [k.2]
  exact h.2.2.2.2

end
end SlabHeat3D.EulerSum
