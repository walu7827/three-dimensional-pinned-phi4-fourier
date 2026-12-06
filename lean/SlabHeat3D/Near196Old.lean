import SlabHeat3D.Near196Offset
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

include scale hd aspect hg in
theorem old196 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0<j)
    (η : ℝ) (q : Path191 (j+1)) (σ : Equiv.Perm (Fin (layerPred j+3)))
    (e : LegPair (layerPred j+3)) (h : ¬latest196 σ e) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      (Real.sqrt n:ℂ)*term196 p (a n) s B η σ e
        (v191 (W n s) B (η/n) (x₀ n s β l η) (j+1) q) else 0) atTop (𝓝 0) := by
  unfold latest196 at h
  push Not at h
  let E := (pairLayout e).trans σ.symm
  have old : ∃ r : Fin 2,3≤(E (.inl r)).val := h
  have t (b c : Bool) := r22_192 p a scale hd aspect g hg ha d hB β l j η q E hj old ![b,c] (0,0,0)
  have z := ((t true false).add (t false true)).const_mul (markCost196 ν B (layerPred j))
  rw [add_zero,mul_zero] at z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [board196 (m:=m) p a scale (d.le.trans hB) η (layerPred j+2)] with n v
  obtain ⟨s,f,w⟩ := v
  simp only [dif_pos s]
  exact offset_bound196 p (a n) s w σ e _

end
end SlabHeat3D.EulerSum
