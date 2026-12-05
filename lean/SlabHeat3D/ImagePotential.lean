import SlabHeat3D.ImageStiffness
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

private theorem coupling_row_bound {ε : ℕ → ℝ} {ℓ : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    ∀ᶠ n : ℕ in atTop,ε n≤Real.sqrt (|ℓ|+1)*((n:ℝ)/packetWidth n^2) := by
  filter_upwards [eventually_gt_atTop 0,
    h.eventually (gt_mem_nhds (show ℓ < |ℓ|+1 by linarith [le_abs_self ℓ]))] with n hn en
  have p : (0:ℝ)<n := by positivity
  have w := packet_width_pos hn
  have e : packetWidth n^4=(n:ℝ)^3 := by
    rw [packetWidth,←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),div_pow,
    show (packetWidth n^2)^2=(n:ℝ)^3 by rw [←e]; ring]
  change (n:ℝ)*ε n^2 < |ℓ|+1 at en
  exact (show ε n^2≤(|ℓ|+1)/n from (le_div_iff₀ p).mpr (by linarith)).trans_eq (by field_simp)

/-- R4 (28) on the actual uncut layers at the scale needed after (47). -/
theorem physical_potential_scale {ν ℓ : ℝ} (hν : 0<ν) {ε : ℕ → ℝ}
    (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (m : ℕ → ℕ) [∀ n,NeZero (m n)] :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ r : Fin (n+1),
      ‖openLayerContrast hν (he n) (hs n) n (m n) r.val‖≤C*((n:ℝ)/packetWidth n^2) := by
  have p := pow_pos hν 4
  obtain ⟨A,hA,a⟩ := open_layer_total_mass hν (by linarith : 3*(ν^4/6)<ν^4)
  refine ⟨A*Real.sqrt (|ℓ|+1),by positivity,?_⟩
  filter_upwards [coupling_row_bound h,(flight_coupling_limits he h).1.eventually
    (gt_mem_nhds (by positivity : 0<ν^4/6))] with n en hn
  intro r
  have b := a n (m n) (ε n) (he n) (le_of_lt hn) (hs n)
  rw [mul_assoc]
  exact (single_le_sum (f:=fun i : Fin (n+1) =>
    ‖openLayerContrast hν (he n) (hs n) n (m n) i.val‖) (fun _ _ => norm_nonneg _)
    (mem_univ r)).trans (b.trans (mul_le_mul_of_nonneg_left en hA))

variable {d b t : ℕ → ℝ} {s : Bool} {k D X T : ℝ} {j : ℕ}
    (h : InteriorRay d b t s k j D X T) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "P" => (fun n => (FlightData.mk (n:=n) (d n) s k (b n) g))
include h hg

theorem InteriorRay.stiffness_rows {J : ℕ} (hj : j≤J) (V : ℕ → ℕ → ℂ)
    (hv : ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ r : Fin (n+1),
      ‖V n r.val‖≤C*((n:ℝ)/packetWidth n^2)) :
    Tendsto (fun n => cLength (rowStiffnessError (P n) (V n) J (t n))) atTop (𝓝 0) := by
  obtain ⟨C,_,c⟩ := h.acceleration_bound g hg hj
  obtain ⟨L,_,l⟩ := h.end_bond_bound g hg J false
  obtain ⟨R,_,u⟩ := h.end_bond_bound g hg J true
  obtain ⟨A,hA,a⟩ := h.train_sup g hg J 0
  obtain ⟨B,hB,bv⟩ := hv
  apply row_scale_limit (C:=B*A+L+R+C)
  filter_upwards [c,l,u,a,bv] with n cn ln un an vn
  intro r
  have z := cn r.val ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ r.isLt⟩
  have v : ‖V n r.val*flightTrain (P n) J 0 (t n) r.val‖≤B*A*packetRowScale n := by
    rw [norm_mul]
    exact (mul_le_mul (vn r) (an _) (norm_nonneg _) (by positivity)).trans_eq
      (by unfold packetRowScale; ring)
  rw [rowStiffnessError,add_mul,add_mul,add_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add v ?_)) ?_)) z
  · split
    · exact ln
    · rw [norm_zero]; exact (norm_nonneg _).trans ln
  · split
    · exact un
    · rw [norm_zero]; exact (norm_nonneg _).trans un

end
end SlabHeat3D
