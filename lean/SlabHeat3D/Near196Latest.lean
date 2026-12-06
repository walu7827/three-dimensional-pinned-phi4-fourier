import SlabHeat3D.Near196Instant
import SlabHeat3D.Near196Offset
import SlabHeat3D.Near196Time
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
/-- The amplification cancels the last layer normalization. Integrate
on a fixed interval first and discard the late part by (193), keeping
its signed phase inside the norm. -/
theorem latest_limit196 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) (hj : 0<j)
    (η : ℝ) (q : Path191 (j+1)) (σ : Equiv.Perm (Fin (layerPred j+3)))
    (e : LegPair (layerPred j+3)) (h : latest196 σ e) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      (Real.sqrt n:ℂ)*term196 p (a n) s B η σ e
        (v191 (W n s) B (η/n) (x₀ n s β l η) (j+1) q) else 0) atTop (𝓝 0) := by
  obtain ⟨b,_,_,tail⟩ := r22_193 p a scale hd aspect g hg ha d hB β l j
  obtain ⟨u,_,size⟩ := r22_191_size p a scale hd aspect g hg ha d hB β l j
  let C := markCost196 ν B (layerPred j)
  let F₀ := fun n (t : ℝ) => ‖if s : 3*ε n<ν^4 then
    term196 p (a n) s B η σ e (propagateSlots (W n s) t
      (u191 (W n s) B (η/n) (x₀ n s β l η) j q)) else 0‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply @short_limit192 F₀ _ (C*(2*(readingScale ν^2*‖u η‖))) (C*(b η+b η))
  · intro t ht
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (instant196 p a scale hd aspect g hg ha d hB β l j hj η q σ e h ht)
  have hb := d.trans_le hB
  filter_upwards [tail,size,board196 (m:=m) p a scale hb.le η (layerPred j+2),eventually_gt_atTop 0]
    with n y z v hn
  obtain ⟨s,f,w⟩ := v
  obtain ⟨g₀,eq⟩ := term_map196 p (a n) s w σ e
  let V := W n s
  let x := x₀ n s β l η
  let K := u191 V B (η/n) x j q
  have sz : layerSize K≤‖u η‖ := (le_add_of_nonneg_right (layer_size_nonneg _)).trans
    ((z s η q).trans (Real.le_norm_self _))
  simp only [F₀,dif_pos s]
  refine ⟨?_,fun t ht => ⟨norm_nonneg _,?_⟩,norm_nonneg _,fun T ht => ?_⟩
  · simp_rw [eq]
    exact cont196 V K g₀
  · exact (instant_bound196 p (a n) s w σ e K ht).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left sz (sq_nonneg _)) (by norm_num)) (mark_cost_pos196 _ _ _))
  let E := (pairLayout e).trans σ.symm
  have hit : touchesNew E := ⟨0,h 0⟩
  have t (b₀ c : Bool) := ((y.choose_spec η q E ![b₀,c] (0,0,0)).2.2 hit T ht)
  simp_rw [eq]
  refine (amplified196 hn hb (η/n) x j q V g₀ T).trans (add_le_add le_rfl ?_)
  rw [←eq]
  refine (offset_bound196 p (a n) s w σ e _).trans ?_
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (t true false) (t false true)) (mark_cost_pos196 _ _ _)

end
end SlabHeat3D.EulerSum
