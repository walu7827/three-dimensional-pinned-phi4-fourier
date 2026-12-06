import SlabHeat3D.Tail200Single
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

include scale hd aspect hg hl in
/-- Apply R21 (186) to the single combined matrix in R22 §6.
The tolerance is chosen after fixing the entire list of (119). -/
theorem total200 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    ∀ r : ℝ,0<r → ∀ᶠ q in atTop,∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,
      Small200 p (a n) s B q r (F n (W n s) β l) := by
  induction l with
  | nil =>
    simpa only [totalInput,bulkSumInput,List.map_nil,List.sum_nil,smul_zero,add_zero] using
      (fun r hr => face200 (m:=m) p a scale hd aspect ha d hB (r:=r) hr)
  | cons u l ih =>
    intro r hr
    have hb := d.trans_le hB
    filter_upwards [ih _ (half_pos hr),packet200 p a scale hd aspect g hg hl hb β inv u
      (half_pos hr)] with k left right
    filter_upwards [left,right,eventual_linear_gap200 p a scale hd aspect hb k] with n x y h
    intro s
    have q : ‖(n:ℂ)/(n+1)‖≤1 := by
      rw [norm_div,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)),
        abs_of_pos (by positivity : 0<(n:ℝ)+1)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have eq : F n (W n s) β (u::l)=fun η => F n (W n s) β l η+
        ((n:ℂ)/(n+1)) • (β u η • productInput (W n s) (wrappedWindow g n) B η u) := by
      funext η
      simp only [totalInput,bulkSumInput,List.map_cons,List.sum_cons,smul_add]
      abel
    dsimp only at eq
    rw [eq]
    exact (x s).mix p (a n) s (h s) (y s) _ q

end
end SlabHeat3D.EulerSum
