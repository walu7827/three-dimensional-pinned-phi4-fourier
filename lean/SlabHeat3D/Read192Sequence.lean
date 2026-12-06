import SlabHeat3D.Read192Limit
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

theorem mixed_sequence192 (hb : 0<B) {C A : ℝ} (hc : 0<C) (ap : 0≤A) (ξ : ℕ → ℝ)
    (x : ∀ n,3*ε n<ν^4 → ComplexSlots (SlabCoord (Site n (m n))) 2)
    (good : ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,0<n ∧ layerSize (x n s)≤A ∧
      ∀ t ∈ Icc (0:ℝ) ((B+1)*n),positionMaximum (W n s) (W n s)⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (j : ℕ) (hj : 0<j) (path : Path191 (j+1))
    (e : MarkLayout (layerPred j+3) (layerPred j+1)) (mix : mixed192 e)
    (c : Fin 2 → Bool) (u : RelativeStep) :
    Tendsto (fun n => if s : 3*ε n<ν^4 then
      Real.sqrt n*(cLength (offset193 u (W n s) 0 e c (v191 (W n s) B (ξ n) (x n s) (j+1) path))/
        Real.sqrt (slabVolume n (m n))) else 0) atTop (𝓝 0) := by
  let sh := fun n => rows193 n (m n) u
  let f := fun n (t : ℝ) => if s : 3*ε n<ν^4 then
    size193 (sh n) (W n s) 0 e c (propagateSlots (W n s) t (u191 (W n s) B (ξ n) (x n s) j path))
    else 0
  apply short_limit192 (F:=f) (A:=readingScale ν^5*(growth192 ν C B j*A))
    (B:=cost193 ν C B (j+1)*A)
  · intro t ht
    apply vanish192 (B:=cost193 ν C B j*A) (mul_nonneg (growth_nonneg192 ν C B j) ap)
    · filter_upwards [good] with n v
      obtain ⟨s,_⟩ := v
      simp only [f,dif_pos s]
      exact div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _)
    intro δ hd
    obtain ⟨K,_,bound⟩ := reduce192 p ht hd
    refine ⟨K,?_⟩
    filter_upwards [good] with n v
    obtain ⟨s,hn,ax,dec⟩ := v
    have prev := previous_layer192 p (a n) s hn hb hc dec (ξ n) (x n s) ax j hj path
    simp only [f,dif_pos s,incoming192]
    exact (bound n (m n) (a n) s e mix (sh n) c _ _
      (div_nonneg (mul_nonneg (cost193_nonneg hc _ _ _) ap) (Real.sqrt_nonneg _)) prev.2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left prev.1 hd.le))
  filter_upwards [good] with n v
  obtain ⟨s,hn,ax,dec⟩ := v
  simp only [f,dif_pos s]
  refine ⟨instant_cont192 _ _ _ _ _,fun t ht => ⟨div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _),?_⟩,
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _)),fun D hd => ?_⟩
  · rw [incoming192]
    exact (raw_dom192 p (a n) s ht (sh n) e mix c _).trans
      (mul_le_mul_of_nonneg_left
        (previous_layer192 p (a n) s hn hb hc dec (ξ n) (x n s) ax j hj path).1
        (pow_nonneg (reading_scale_pos ν).le _))
  exact (mul_le_mul_of_nonneg_left (offset193_le u (W n s) 0 e c _) (Real.sqrt_nonneg n)).trans
    (cut192 p (a n) s hn hb hc dec (ξ n) (x n s) ax j path (sh n) e mix c hd)

end
end SlabHeat3D.EulerSum
