import SlabHeat3D.M4ThetaSlot
import SlabHeat3D.M4WeakSecondBound
import SlabHeat3D.SlotCoverage

/-!
# M4: le:gr-weak in the paper's form

growing.tex, le:gr-weak: fix `x` in degrees `2..d_*` with `‖x‖+‖Π_W𝒦^*x‖≤1`;
for even `4≤j≤4k+12`, `d_j(x)≤n^{-1/2}e^{C(k+1)^5}` and
`|⟨x,O_j𝖢_jY⟩|≤n^{-1/2}e^{C(k+1)^5}‖Y‖_j`.

The slab bounds `slab_gr_weak_first`, `slab_gr_weak_second` hold for a test
`y` whose grades `Π_l𝒦y`, `l∈W`, are bounded. The paper applies them "after
applying `Θ`": `y=Θx` has `Π_l𝒦Θx=ΘΠ_l𝒦^*x` (`grV_kg_theta`, from
`𝒦_V^*=Θ𝒦_VΘ`), its coefficients are `σx_j` (`theta_slotObservable`), the
readings are unchanged (`dRead_revT`), and `Θ𝖢_jΘ=𝖢_j^*` (`revT_cSum_drift`).
The coefficients `x_j` exist by `slot_grade_surjective` (`exists_coefs`).

Here `𝖢_j=∑_l(C^T)_l`, `C` the energy drift.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "O" => slotObservable hν zero_le_one hε
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) hν zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) hν zero_le_one hε
local notation "PW" => projW (n:=n) (M:=M) hν zero_le_one hε
local notation "TV" => thetaV (n:=n) (M:=M) hν zero_le_one hε

/-- `Π_l𝒦Θx=ΘΠ_l𝒦^*x`. -/
theorem grV_kg_theta (hn : 0<n) (m : ℕ) (l : Fin (m+2)) (x : PS (2*(m+1))) :
    GR m l (KG (m+1) (TV _ x))=TV _ (GR m l (ContinuousLinearMap.adjoint (KG (m+1)) x)) := by
  rw [kgV_adjoint_theta hν zero_le_one hε hn (m+1)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [thetaV_grV,thetaV_twice]

/-- `Π_lΠ_W=Π_l` for `l∈W`. -/
theorem grV_projW (m : ℕ) (l : Fin (m+2)) (h2 : 2 ≤ (l:ℕ)) (hm : (l:ℕ) ≤ m) (v : PS (2*(m+1))) :
    GR m l (PW m v)=GR m l v := by
  simp only [projW,gradeProj,ContinuousLinearMap.sum_apply,map_sum]
  rw [Finset.sum_eq_single l]
  · exact congrArg (fun T => T v) (grV_idem hν zero_le_one hε m l)
  · intro b _ hb
    exact congrArg (fun T => T v) (grV_orth hν zero_le_one hε m l b (Ne.symm hb))
  · intro hl
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,hm⟩) hl

include hs in
/-- The top coefficients `x_j` of the grades of `y`. -/
theorem exists_coefs (m : ℕ) (y : PS (2*(m+1))) :
    ∃ xc : (k : ℕ) → SlotArray J (2*k+2),(∀ k,SlotSymmetric (xc k)) ∧
      ∀ k (hk : k ≤ m),(O U (xc k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H) := by
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) hν zero_le_one hε hs).1
  have hex : ∀ k : ℕ,∃ a : SlotArray J (2*k+2),SlotSymmetric a ∧
      ∀ hk : k ≤ m,(O U a).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H) := by
    intro k
    by_cases hk : k ≤ m
    · have hmem := grV_next hν zero_le_one hε m ⟨k+1,by omega⟩ (by simp) y
      simp only [Nat.add_sub_cancel] at hmem
      obtain ⟨a,ha,e⟩ := slot_grade_surjective hν zero_le_one hε U U⁻¹ inv (⟨_,hmem⟩ :
        gibbsNextGrade (n:=n) (M:=M) hν zero_le_one hε (2*k))
      exact ⟨a,ha,fun _ => congrArg Subtype.val e⟩
    · exact ⟨0,fun _ _ => rfl,fun h => absurd h hk⟩
  choose xc hxc using hex
  exact ⟨xc,fun k => (hxc k).1,fun k hk => (hxc k).2 hk⟩

set_option maxHeartbeats 1600000 in
include hs in
/-- **le:gr-weak on the slab, in the paper's form.** For a test `x` with
`‖x‖≤1`, `‖Π_W𝒦^*x‖≤1` and top coefficients `x_j`, at degree
`j=2(i+1)+2≤4k+12`: `d_j(x)≤n^{-1/2}e^{C(k+1)^5}` and
`|⟨x,O_j𝖢_jY⟩|≤n^{-1/2}e^{C_2(k+1)^5}‖Y‖`. -/
theorem slab_gr_weak {C L Cg C1 C2 : ℝ} (hc : 0<C) (hL : 0 ≤ L)
    (hCg : diagonalExponent ν 1 ≤ Cg) (hCg0 : 0 ≤ Cg) (hC1 : 1 ≤ C1)
    (hEA : ∀ k i0 h : ℕ,i0 ≤ 2*k+6 →
      weakE ν C L (gibbsRb Cg (i0+h+1)) (Real.sqrt 2) (i0+h)*(2+L) ≤
        Real.exp (C1*((k:ℝ)+1)^5*(11/10:ℝ)^h/2))
    (hC2 : ∀ k i : ℕ,i ≤ 2*k+6 →
      (((2*(i+1)+2).factorial:ℕ):ℝ)*secK ν L (Real.sqrt 2) (gibbsRb Cg i) i ≤
        Real.exp (C2*((k:ℝ)+1)^5))
    (hn : 0<n) (hε' : ε ≤ L/Real.sqrt n)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) n,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {k i m : ℕ} (hi : i ≤ 2*k+4)
    (hm : (⌈10*(k:ℝ)+1000*Real.log (2+Real.log n)⌉₊:ℝ) ≤ m+1)
    (hlog : 20*(C1*((k:ℝ)+1)^5) ≤ Real.log n)
    (small : ε*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (hεN : 6*(ε/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 1)
    (x : PS (2*(m+1))) (hx : ‖x‖ ≤ 1) (hKx : ‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) x)‖ ≤ 1)
    (xc : (k : ℕ) → SlotArray J (2*k+2)) (hxc : ∀ k,SlotSymmetric (xc k))
    (exc : ∀ k (hk : k ≤ m),(O U (xc k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H))
    (Y : Ten J (2*(i+1)+2)) :
    dRead U (WithLp.toLp 2 (xc (i+1)) : Ten J (2*(i+1)+2)) ≤
        (Real.sqrt n)⁻¹*Real.exp ((Real.log (15+physRowConst ν^2*Real.sqrt 2)+2*C1)*((k:ℝ)+1)^5) ∧
      |⟪(x : H),(O U (cSum (energyDriftMatrix U)ᵀ Y).ofLp).val⟫_ℝ| ≤
        (Real.sqrt n)⁻¹*Real.exp (C2*((k:ℝ)+1)^5)*‖Y‖ := by
  set y := TV _ x with hydef
  have hy : ‖y‖ ≤ 1 := by rw [hydef,thetaV_norm]; exact hx
  have hKW : ∀ l : Fin (m+2),2 ≤ (l:ℕ) → (l:ℕ) ≤ m →
      ‖((GR m l (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ 1 := by
    intro l h2 hlm
    have e := grV_kg_theta hν hε hn m l x
    rw [← hydef] at e
    have : ‖((GR m l (KG (m+1) y) : PS (2*(m+1))) : H)‖=‖GR m l (KG (m+1) y)‖ := rfl
    rw [this,e,thetaV_norm,← grV_projW hν hε m l h2 hlm]
    exact (grV_norm_le hν zero_le_one hε m l _).trans hKx
  -- the coefficients of `Θx`
  have hyc : ∀ k,SlotSymmetric (signT (xc k)) := fun k => signT_symm (hxc k)
  have eyc : ∀ k (hk : k ≤ m),(O U (signT (xc k))).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H) := by
    intro k hk
    rw [← theta_slotObservable hν zero_le_one hε,exc k hk,hydef,thetaV_grV]
    rfl
  have hu : (U)ᵀ=U := root_symm hν zero_le_one hε hs
  constructor
  · have h1 := slab_gr_weak_first hν hε hs hc hL hCg hCg0 hC1 hEA hn hε' decay hi hm hlog small hεN
      y hy hKW (fun k => signT (xc k)) hyc eyc
    rwa [toLp_signT,dRead_revT] at h1
  · have h2 := slab_gr_weak_second hν hε hs hL hCg hCg0 hC2 hn hε' (by omega) hm small hεN
      y hy hKW (fun k => signT (xc k)) hyc eyc (revT momentumSign Y)
    rw [norm_revT momentumSign momentumSign_sq'] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1
    have hZ : signT (cSum (energyDriftMatrix U)ᵀ Y).ofLp=(cSum (energyDriftMatrix U) (revT momentumSign Y)).ofLp := by
      have e1 := toLp_signT (cSum (energyDriftMatrix U)ᵀ Y).ofLp
      rw [WithLp.toLp_ofLp,revT_cSum_drift hu Y] at e1
      have := congrArg WithLp.ofLp e1
      simpa using this
    rw [← hZ,← theta_slotObservable hν zero_le_one hε,real_inner_comm]
    change _=⟪thetaH ν 1 ε _,thetaH ν 1 ε (x : H)⟫_ℝ
    exact (LinearIsometry.inner_map_map _ _ _).symm

end

end SlabHeat3D
