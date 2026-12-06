import SlabHeat3D.Return198Birth
import SlabHeat3D.Return197Physical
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

include scale hd aspect hg in
/-- At zero time a pair containing an old leg is small on U itself.
There is no layer integration and no extra square root of n. -/
theorem birth_limit198 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (t : Path191 (j+1)) (hj : 0<j)
    (e : MarkLayout (layerPred j+3) (layerPred j+1)) (old : ∃ r : Fin 2,3≤(e (.inl r)).val) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let x := halfSlots (F n (W n s) β l η)
      size193 (rows193 n (m n) (0,0,0)) (W n s) 0 e (fun _ => false) (u191 (W n s) B (η/n) x j t)
      else 0) atTop (𝓝 0) := by
  have hb := d.trans_le hB
  obtain ⟨E,C,ep,_,cp,decay⟩ := slab_position_decay p (show 0≤B+1 by linarith) hd
  obtain ⟨H,_,size⟩ := board190_scale a scale
  obtain ⟨w,_,wp,bound⟩ := envelope191 (m:=m) p a scale g hg ha d hB β l
  let L := Real.sqrt 2*(w η/2)
  have pos := wp η
  have lp : 0≤L := by unfold L; positivity
  apply vanish192 (B:=cost193 ν C B j*L) (mul_nonneg (growth_nonneg192 ν C B j) lp)
  · filter_upwards with n
    split
    · exact div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _)
    · exact le_rfl
  intro ρ hp
  obtain ⟨K,red⟩ := birth_pair198 p hp
  refine ⟨K,?_⟩
  filter_upwards [size,aspect,bound,growing_coupling_small ep H,fourth_boards p a scale]
    with n z ar g₀ small board
  obtain ⟨s,hn⟩ := board
  rw [dif_pos s]
  let x := halfSlots (F n (W n s) β l η)
  have ax : layerSize x≤L := by
    have v := input_pair_scale (g₀ s η) (1/2)
    rw [show ‖(1/2:ℂ)‖*w η=w η/2 by norm_num; ring] at v
    exact quadratic_matrix_size _ (by positivity) (input_row_mass (by positivity) v)
  have dec := fun r (hr : r ∈ Icc (0:ℝ) ((B+1)*n)) =>
    decay n (m n) ar _ (a n) (small _ z) s r hr.1 hr.2
  have prev := previous_layer192 p (a n) s hn hb cp dec (η/n) x ax j hj t
  have eq := incoming192 (W n s) B (η/n) x j t (rows193 n (m n) (0,0,0)) e (fun _ => false) 0
  simp only [propagate_zero] at eq
  exact eq.le.trans ((red n (m n) (a n) s e old _ _ _ _
    (div_nonneg (mul_nonneg (cost193_nonneg cp _ _ _) lp) (Real.sqrt_nonneg _)) prev.2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left prev.1 hp.le)))

include scale hd aspect hg in
/-- In particular this gives the old part of the six-to-four reading
in (198) at j=1. The returning row here is position. -/
theorem r22_198_old (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ)
    (η : ℝ) (t : Path191 (j+1)) (hj : 0<j)
    (σ : Equiv.Perm (Fin (layerPred j+3))) (old : hasOld197 σ) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      let x := halfSlots (F n (W n s) β l η)
      layerSize (send197 (W n s) false (triple197 (W n s) σ (u191 (W n s) B (η/n) x j t)))
      else 0) atTop (𝓝 0) := by
  obtain ⟨τ,hτ,eq⟩ := choose_pair197 σ old
  have h := (birth_limit198 p a scale hd aspect g hg ha d hB β l j η t hj (pair197 τ) hτ).const_mul
    (readingScale ν^2)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards with n
    split
    · exact layer_size_nonneg _
    · exact le_rfl
  filter_upwards with n
  by_cases s : 3*ε n<ν^4
  · simp only [dif_pos s]
    rw [eq]
    exact third_bound197 p (a n) s false τ _
  · simp only [dif_neg s,mul_zero,le_refl]

end
end SlabHeat3D.EulerSum
