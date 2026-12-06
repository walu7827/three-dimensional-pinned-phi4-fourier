import SlabHeat3D.ClockRemoveShort
import SlabHeat3D.ClockWindowError
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- R6 §5 through the common frequency average of (54). For every
tolerance the original Hartree objects exist on the whole eventual
tail. No condition on the first few boards enters the limit. -/
theorem reference_clock_average {ν α δ b A ℓ : ℝ}
    (p : 0<ν) (hα : 0<α) (hd : 0<δ) (hb : δ≤b) (ha : 0≤A) (hl : 0<ℓ)
    (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n) :
    ∀ η : ℝ,0<η → ∀ᶠ n in atTop,∃ hs : 3*ε n<ν^4,
      let W := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
      let c := hartreeProfile n (m n) p oneSpring (he n) hs
      ‖((ε n:ℂ)^2)*middleReading (α*ε n^2) (δ*n) (b*n) (referenceSimplex W c)-
        (ℓ:ℂ)*clockBand (α*δ*ℓ) (α*b*ℓ) α (clockCollision ν p ℓ)‖<η := by
  obtain ⟨C,_,e⟩ := reference_approximation (R := α) p hd hb ha hl
  have hm := clock_transverse_growth ha m aspect
  have ends := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hα.le) hl.le
  let L := (ℓ:ℂ)*clockBand (α*δ*ℓ) (α*b*ℓ) α (clockCollision ν p ℓ)
  let F := fun j : ℕ => (ℓ:ℂ)*clockBand (α*δ*ℓ) (α*b*ℓ) α (averagedShort ν ℓ j)
  have lim : Tendsto F atTop (𝓝 L) := clock_remove_short p hl ε m he scale hm α ends
  intro η hη
  have small : Tendsto (fun j : ℕ => C*(j:ℝ)^(-(1/6):ℝ)+‖F j-L‖) atTop (𝓝 0) := by
    simpa using (clock_window_error_removed C).add (lim.sub_const L).norm
  obtain ⟨j,hj,t⟩ := ((eventually_ge_atTop (1:ℕ)).and (small.eventually (gt_mem_nhds hη))).exists
  have one : 1≤(j:ℝ) := by exact_mod_cast hj
  have v := clock_window_error_limit (flight_coupling_limits he scale).1 C j
  have w := board_clock_window_limit p hα hb hl ε m he scale hm j
  have good := (v.add (w.sub_const L).norm).eventually
    (gt_mem_nhds (show C*(j:ℝ)^(-(1/6):ℝ)+‖F j-L‖<η from t))
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd
  filter_upwards [e ε m he scale aspect,scale.eventually (lt_mem_nhds hl),
    grow.eventually (eventually_ge_atTop (j:ℝ)),good] with n h pos len g
  obtain ⟨hs,r⟩ := h
  refine ⟨hs,?_⟩
  have ep : 0<ε n^2 := pos_of_mul_pos_right pos (Nat.cast_nonneg n)
  have a := r α j hα le_rfl one len
  dsimp only at a ⊢
  rw [←board_clock_window_eq n (m n) p (he n) hs (mul_pos hα ep) δ b
    (zero_le_one.trans one)] at a
  exact lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _
    (boardClockWindow n (m n) p (he n) α δ b j) L).trans (add_le_add_left a _)) g

end
end SlabHeat3D
