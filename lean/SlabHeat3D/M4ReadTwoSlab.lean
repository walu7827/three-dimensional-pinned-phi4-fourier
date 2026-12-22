import SlabHeat3D.M4ReadTwoTen
import SlabHeat3D.M4ReadOneTen

/-!
# M4: the slab constants of le:gr-read (ii)

growing.tex, proof of le:gr-read: "By Lemma le:decay and Corollary co:mixed,
every entry of `U(t)` or `U(t)^*` between two physical columns is at most
`Cϱ(t)`, and the matrices are uniformly bounded." For the tensor cases
`gr_read_two_a–e` the propagated reading columns are `U(t)^*c(i)=e^{tC}c(i)`
(`flowMat_transpose_mulVec`) and the inserted columns are physical columns
`e_l` at the site `l`:

* `slab_entry_le` — `|e_l·e^{tC}c(i)|≤mixedCost44·(1+t)^{-14/13}`;
* `slab_prop_bessel`, `slab_prop_length` — the propagated reading columns
  have the Bessel and length bounds of the unpropagated ones (contraction);
* `site_row_bessel`, `site_row_length` (from `M4ReadOneSlab`) for `e_l`.
-/

namespace SlabHeat3D
open Matrix FiniteMin Tensor Function

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- **An entry between an inserted physical column and a propagated reading
column.** -/
theorem slab_entry_le {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p' p : Bool) (τ : I → Option I) (l i : I) :
    |siteReadingRow U⁻¹ p' l ⬝ᵥ mflow (energyDriftMatrix U) t (offCol U p τ i)| ≤
      EulerSum.mixedCost44 ν C*markDecay t := by
  unfold offCol
  cases h : τ i with
  | none =>
    simp only [map_zero,dotProduct_zero,abs_zero]
    exact mul_nonneg (EulerSum.mixed_cost_pos hc).le (mark_decay_pos ht).le
  | some j =>
    have e : siteReadingRow U⁻¹ p' l ⬝ᵥ mflow (energyDriftMatrix U) t (siteReadingRow U⁻¹ p j)=
        EulerSum.forward44 U t p p' j l := by
      change siteReadingRow U⁻¹ p' l ⬝ᵥ oneStateFlow U t (siteReadingRow U⁻¹ p j)=_
      rw [← coefficient_state_flow_duality,dotProduct_comm]; rfl
    rw [e]
    exact EulerSum.mixed_forward_bound hν hε hs hc ht decay p p' j l

/-- The propagated reading columns keep the Bessel bound. -/
theorem slab_prop_bessel (p : Bool) (τ : I → Option I) (hτ : OptInj τ) {t : ℝ} (ht : 0 ≤ t) (v : J → ℝ) :
    ∑ i,(v ⬝ᵥ mflow (energyDriftMatrix U) t (offCol U p τ i))^2 ≤ physRowConst ν*(v ⬝ᵥ v) := by
  have hAT := transpose_dissipative _ _ (slab_drift_dissipative (n:=n) (M:=M) hν hε hs)
  have e : ∀ i,v ⬝ᵥ mflow (energyDriftMatrix U) t (offCol U p τ i)=
      mflow (energyDriftMatrix U)ᵀ t v ⬝ᵥ offCol U p τ i := fun i => by
    rw [dotProduct_comm,mflow_dual,dotProduct_comm]
  simp_rw [e]
  exact (offCol_bessel hν hε hs p τ hτ _).trans (mul_le_mul_of_nonneg_left
    (mflow_contract _ _ hAT slab_gamma_nonneg ht v) (physRowConst_nonneg ν))

/-- The propagated reading columns keep the length bound. -/
theorem slab_prop_length (p : Bool) (τ : I → Option I) {t : ℝ} (ht : 0 ≤ t) (i : I) :
    mflow (energyDriftMatrix U) t (offCol U p τ i) ⬝ᵥ mflow (energyDriftMatrix U) t (offCol U p τ i) ≤
      physRowConst ν :=
  (mflow_contract _ _ (slab_drift_dissipative hν hε hs) slab_gamma_nonneg ht _).trans
    (offCol_length hν hε hs p τ i)

theorem one_le_physRowConst (ν : ℝ) : 1 ≤ physRowConst ν := le_max_left _ _

/-- **le:gr-read (ii) on the slab, `|J|=2`, `r=1`**: `‖D_IU(t)^{⊗3}E_J‖≤Cϱ(t)`. -/
theorem slab_gr_read_two_b {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {u : Fin j}
    (hu : u ∉ Set.range sl) {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (q0 q1 : Bool)
    (w : I → Ten J j) :
    ∑ q : I × (Rest sl → J),read3 sl hsl (fun k i => offCol U (p k) (τ k) i)
        (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (∑ l,legOp (colMat d (siteReadingRow U⁻¹ q0 l)) (sl 0)
          (legOp (colMat d (siteReadingRow U⁻¹ q1 l)) u (w l)))) q^2 ≤
      physRowConst ν*(EulerSum.mixedCost44 ν C*markDecay t)^2*(physRowConst ν*physRowConst ν^2)*
        ∑ l,‖w l‖^2 := by
  refine gr_read_two_b sl hsl d hu _ _ _ _ w (fun i l => ?_) (fun v => ?_) (one_le_physRowConst ν)
    (fun i => ?_) (physRowConst_nonneg ν) (site_row_bessel hν hε hs q1)
  · rw [flowMat_transpose_mulVec]; exact slab_entry_le hν hε hs hc ht decay _ _ _ l i
  · simp_rw [flowMat_transpose_mulVec]; exact slab_prop_bessel hν hε hs _ _ (hτ 1) ht v
  · rw [flowMat_transpose_mulVec]; exact slab_prop_length hν hε hs _ _ ht i

/-- **le:gr-read (ii) on the slab, `|J|=2`, `r=2`** (`J⊂I`). -/
theorem slab_gr_read_two_d {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {C t : ℝ} (hc : 0<C)
    (ht : 0 ≤ t) (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (q0 q1 : Bool)
    (w : I → Ten J j) :
    ∑ q : I × (Rest sl → J),read3 sl hsl (fun k i => offCol U (p k) (τ k) i)
        (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (∑ l,legOp (colMat d (siteReadingRow U⁻¹ q0 l)) (sl 0)
          (legOp (colMat d (siteReadingRow U⁻¹ q1 l)) (sl 1) (w l)))) q^2 ≤
      ((EulerSum.mixedCost44 ν C*markDecay t)^2*(physRowConst ν*physRowConst ν))*(physRowConst ν*1^2)*
        ∑ l,‖w l‖^2 := by
  refine gr_read_two_d sl hsl d _ _ _ _ w (physRowConst_nonneg ν) (physRowConst_nonneg ν)
    (fun i l => ?_) (site_row_bessel hν hε hs q1) (fun i => ?_) (fun v => ?_)
  · rw [flowMat_transpose_mulVec]; exact slab_entry_le hν hε hs hc ht decay _ _ _ l i
  · rw [flowMat_transpose_mulVec]; exact slab_prop_length hν hε hs _ _ ht i
  · simp_rw [flowMat_transpose_mulVec]; exact slab_prop_bessel hν hε hs _ _ (hτ 2) ht v

/-- **le:gr-read (ii) on the slab, `|J|=3`, `r=1`.** -/
theorem slab_gr_read_two_a {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {u0 u1 : Fin j}
    (hu0 : u0 ∉ Set.range sl) (hu1 : u1 ∉ Set.range sl) {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (q : Fin 3 → Bool)
    (w : I → Ten J j) :
    ∑ x : I × (Rest sl → J),read3 sl hsl (fun k i => offCol U (p k) (τ k) i)
        (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (∑ l,legOp (colMat d (siteReadingRow U⁻¹ (q 0) l)) (sl 0)
          (legOp (colMat d (siteReadingRow U⁻¹ (q 1) l)) u0
            (legOp (colMat d (siteReadingRow U⁻¹ (q 2) l)) u1 (w l))))) x^2 ≤
      (physRowConst ν*physRowConst ν)*(EulerSum.mixedCost44 ν C*markDecay t)^2*
        (physRowConst ν*physRowConst ν^2)*∑ l,‖w l‖^2 := by
  refine gr_read_two_a sl hsl d hu0 hu1 _ _ _ _ _ w (fun i l => ?_) (fun v => ?_) (one_le_physRowConst ν)
    (fun i => ?_) (physRowConst_nonneg ν) (site_row_bessel hν hε hs (q 1)) (physRowConst_nonneg ν)
    (fun l => site_row_length hν hε hs (q 2) l)
  · rw [flowMat_transpose_mulVec]; exact slab_entry_le hν hε hs hc ht decay _ _ _ l i
  · simp_rw [flowMat_transpose_mulVec]; exact slab_prop_bessel hν hε hs _ _ (hτ 1) ht v
  · rw [flowMat_transpose_mulVec]; exact slab_prop_length hν hε hs _ _ ht i

/-- **le:gr-read (ii) on the slab, `|J|=3`, `r=2`.** -/
theorem slab_gr_read_two_c {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {u : Fin j}
    (hu : u ∉ Set.range sl) {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (q : Fin 3 → Bool)
    (w : I → Ten J j) :
    ∑ x : I × (Rest sl → J),read3 sl hsl (fun k i => offCol U (p k) (τ k) i)
        (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (∑ l,legOp (colMat d (siteReadingRow U⁻¹ (q 0) l)) (sl 0)
          (legOp (colMat d (siteReadingRow U⁻¹ (q 1) l)) (sl 1)
            (legOp (colMat d (siteReadingRow U⁻¹ (q 2) l)) u (w l))))) x^2 ≤
      physRowConst ν*((EulerSum.mixedCost44 ν C*markDecay t)*(physRowConst ν))^2*(physRowConst ν*1^2)*
        ∑ l,‖w l‖^2 := by
  have hK : ∀ i l,|siteReadingRow U⁻¹ (q 1) l ⬝ᵥ (flowMat (energyDriftMatrix U)ᵀ t)ᵀ *ᵥ offCol U (p 1) (τ 1) i| ≤
      physRowConst ν := by
    intro i l
    rw [flowMat_transpose_mulVec]
    set a := siteReadingRow U⁻¹ (q 1) l
    set b := mflow (energyDriftMatrix U) t (offCol U (p 1) (τ 1) i)
    have h1 := site_row_length hν hε hs (q 1) l
    have h2 := slab_prop_length hν hε hs (p 1) (τ 1) ht i
    have cs : (a ⬝ᵥ b)^2 ≤ (a ⬝ᵥ a)*(b ⬝ᵥ b) := by
      simpa [dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hR := physRowConst_nonneg ν
    have ha0 : 0 ≤ a ⬝ᵥ a := by simpa [dotProduct,sq] using Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg (a x)
    have hb0 : 0 ≤ b ⬝ᵥ b := by simpa [dotProduct,sq] using Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => sq_nonneg (b x)
    have : (a ⬝ᵥ b)^2 ≤ physRowConst ν^2 := cs.trans (by nlinarith)
    exact abs_le_of_sq_le_sq' this hR |> fun h => abs_le.mpr h
  refine gr_read_two_c sl hsl d hu _ _ _ _ _ w (fun i l => ?_) hK (fun v => ?_) (physRowConst_nonneg ν)
    (site_row_bessel hν hε hs (q 2))
  · rw [flowMat_transpose_mulVec]; exact slab_entry_le hν hε hs hc ht decay _ _ _ l i
  · simp_rw [flowMat_transpose_mulVec]; exact slab_prop_bessel hν hε hs _ _ (hτ 2) ht v

/-- **le:gr-read (ii) on the slab, `J=I`.** -/
theorem slab_gr_read_two_e {j : ℕ} (sl : Fin 3 → Fin j) (hsl : Injective sl) (d : J) {C t : ℝ} (hc : 0<C)
    (ht : 0 ≤ t) (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k)) (q : Fin 3 → Bool)
    (w : I → Ten J j) :
    ∑ x : I × (Rest sl → J),read3 sl hsl (fun k i => offCol U (p k) (τ k) i)
        (u3 sl (flowMat (energyDriftMatrix U)ᵀ t) (∑ l,legOp (colMat d (siteReadingRow U⁻¹ (q 0) l)) (sl 0)
          (legOp (colMat d (siteReadingRow U⁻¹ (q 1) l)) (sl 1)
            (legOp (colMat d (siteReadingRow U⁻¹ (q 2) l)) (sl 2) (w l))))) x^2 ≤
      ((EulerSum.mixedCost44 ν C*markDecay t)*(physRowConst ν*physRowConst ν))*
        ((EulerSum.mixedCost44 ν C*markDecay t)*(physRowConst ν*physRowConst ν))*∑ l,‖w l‖^2 := by
  have hK0 : 0 ≤ EulerSum.mixedCost44 ν C*markDecay t :=
    mul_nonneg (EulerSum.mixed_cost_pos hc).le (mark_decay_pos ht).le
  refine gr_read_two_e sl hsl d _ _ (fun k l => siteReadingRow U⁻¹ (q k) l) w hK0 (physRowConst_nonneg ν)
    (physRowConst_nonneg ν) (physRowConst_nonneg ν) (physRowConst_nonneg ν) (fun i l => ?_)
    (fun k => site_row_bessel hν hε hs (q k)) (fun k i => ?_) (fun k v => ?_)
    (fun k l => site_row_length hν hε hs (q k) l)
  · rw [flowMat_transpose_mulVec]; exact slab_entry_le hν hε hs hc ht decay _ _ _ l i
  · rw [flowMat_transpose_mulVec]; exact slab_prop_length hν hε hs _ _ ht i
  · simp_rw [flowMat_transpose_mulVec]; exact slab_prop_bessel hν hε hs _ _ (hτ k) ht v

end

end SlabHeat3D
