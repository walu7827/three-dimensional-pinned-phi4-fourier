import SlabHeat3D.M4TwoInd
import SlabHeat3D.M4DuhSplit
import SlabHeat3D.M4DescentRec
import SlabHeat3D.M4ReadBridge

/-!
# M4: the zero-time reading of a level tensor, cut at a time window

growing.tex, proof of le:gr-identities: "At each outermost reading cut at `U_*`". For a level
tensor `W(r)=∫_0^r e^{(r-u)A}f(u)du` with `A=n𝖢_j-s`, `s≥0` (`levGen`), split
`W(r)=e^{TA}W(r-T)+∫_{r-T}^r e^{(r-u)A}f(u)du` (`duh_split`). The propagated part moves the
reading times to `nT` (`exp_read_shift`), where le:twoleg (`TwoRd`, along the recursion
`rec_twoRd`) gives `A·brk(nT)`; the window part is read by Bessel (`readM_bessel`), at the cost
`∫_{r-T}^r‖f‖` (`duh_split_le`). With `nT=U_*` both are small.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- **A zero-time two-leg reading is bounded by the norm** (Bessel on the first marked slot,
unit-size rows on the second). -/
theorem read0_le {j : ℕ} (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (p : Fin 2 → Bool)
    (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k)) (V : Ten J j) :
    ‖readML s2 hs2 (rdCol hν hε hs (fun _ => 0) p τm) V‖ ≤ physRowConst ν*‖V‖ := by
  have P0 := physRowConst_nonneg ν
  have col : ∀ k i,rdCol hν hε hs (fun _ => 0) p τm k i=offCol U (p k) (τm k) i := by
    intro k i; simp only [rdCol,mflow_zero]
  have hb := readM_bessel s2 hs2 (rdCol hν hε hs (fun _ => 0) p τm) 0 P0
    (fun v => by simp only [col]; exact offCol_bessel hν hε hs (p 0) (τm 0) (hτm 0) v)
    (fun k _ i => by simp only [col]; exact offCol_length hν hε hs (p k) (τm k) i) V
  rw [← norm_readML_sq] at hb
  have e : physRowConst ν*physRowConst ν^(2-1)*‖V‖^2=(physRowConst ν*‖V‖)^2 := by norm_num; ring
  rw [e] at hb
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hb

/-- **The cut reading**: a level tensor read at zero time costs `A·brk(nT)` from the
propagated part and `∫_{r-T}^r‖f‖` from the window. -/
theorem read_cut (hn : 0<n) {j : ℕ} {s0 : ℝ} (hs0 : 0 ≤ s0) {f : ℝ → Ten J j} (hf : Continuous f)
    {r T Th A : ℝ} (hT : 0 ≤ T) (hTh : n*T ≤ Th)
    (htw : TwoRd hν hε hs (duh (levGen hν hε hs j n s0) f (r-T)) Th A)
    (s2 : Fin 2 → Fin j) (hs2 : Injective s2) (p : Fin 2 → Bool)
    (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k)) :
    ‖readML s2 hs2 (rdCol hν hε hs (fun _ => 0) p τm) (duh (levGen hν hε hs j n s0) f r)‖ ≤
      A*brk n (n*T)+physRowConst ν*∫ u in (r-T)..r,‖f u‖ := by
  set B := levGen (n:=n) (M:=M) hν hε hs j n s0
  set R := readML s2 hs2 (rdCol hν hε hs (fun _ => 0) p τm)
  set Y := NormedSpace.exp (T • B) (duh B f (r-T))
  have hB : ∀ v,⟪B v,v⟫_ℝ ≤ 0 := fun v => by
    have := levGen_dis hν hε hs hn j (Nat.cast_nonneg n) s0 v
    rw [real_inner_comm]
    exact this.trans (by nlinarith [sq_nonneg ‖v‖])
  have win : ‖R (duh B f r-Y)‖ ≤ physRowConst ν*∫ u in (r-T)..r,‖f u‖ :=
    (read0_le hν hε hs s2 hs2 p τm hτm _).trans
      (mul_le_mul_of_nonneg_left (duh_split_le B hB hf hT) (physRowConst_nonneg ν))
  have ey : Y=Real.exp (-(s0*T)) • NormedSpace.exp ((T*n) • cSum (j:=j) (D)ᵀ) (duh B f (r-T)) := by
    simp only [Y,B,levGen]
    rw [exp_level_split]; rfl
  have prop : ‖R Y‖ ≤ A*brk n (n*T) := by
    rw [ey,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(s0*T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := exp_read_shift hν hε hs s2 hs2 (t:=T*n) (by positivity) (fun _ => 0) p τm (Sum.inl ⟨0,0,0⟩) (duh B f (r-T))
    have h3 := htw s2 hs2 (n*T) (fun _ => T*n+0) (by positivity) (fun _ => by simp [mul_comm])
      (fun _ => by simpa [mul_comm] using hTh) p τm hτm
    have h4 : 0 ≤ ‖R (NormedSpace.exp ((T*n) • cSum (j:=j) (D)ᵀ) (duh B f (r-T)))‖ := norm_nonneg _
    calc Real.exp (-(s0*T))*‖R (NormedSpace.exp ((T*n) • cSum (j:=j) (D)ᵀ) (duh B f (r-T)))‖
        ≤ 1*‖R (NormedSpace.exp ((T*n) • cSum (j:=j) (D)ᵀ) (duh B f (r-T)))‖ :=
          mul_le_mul_of_nonneg_right h1 h4
      _ ≤ A*brk n (n*T) := by rw [one_mul]; exact h2.trans h3
  calc ‖R (duh B f r)‖=‖R (duh B f r-Y)+R Y‖ := by rw [← map_add,sub_add_cancel]
    _ ≤ ‖R (duh B f r-Y)‖+‖R Y‖ := norm_add_le _ _
    _ ≤ _ := by linarith

section rec

/-- **The source of the level `(i,l)`**: `χS_0`, `b_0𝒫Z_{0,l}`, `nε𝖱Z_{i,0}` and
`nε𝖱Z_{i,l+1}+b_0𝒫Z_{i+1,l}`. -/
def recSrc (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → (ℤ × ℤ))
    (χ : ℝ → ℝ) (S0 : Ten J 4) : (i : ℕ) → ℕ → ℝ → Ten J (2*i+4)
  | 0,0 => fun r => χ r • S0
  | 0,l+1 => fun r => b0 • grP U H a τ z 4 (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 l r)
  | i+1,0 => fun r => (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 r)
  | i+1,l+1 => fun r => (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i (l+1) r)+
      b0 • grP U H a τ z (2*(i+1)+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)

variable (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → (ℤ × ℤ))
variable (χ : ℝ → ℝ) (S0 : Ten (SlabCoord (Site n M)) 4)

theorem recSlab_duh : ∀ (i l : ℕ),recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l=
    duh (levGen (n:=n) (M:=M) hν hε hs (2*i+4) n (sc i)) (recSrc (n:=n) (M:=M) hν hε hs b0 H sc a τ z χ S0 i l)
  | 0,0 => rfl
  | 0,l+1 => by
    funext r
    simp only [recSlab,recZ,levelZ,recSrc,levGen]
    congr 1; funext u; simp
  | i+1,0 => rfl
  | i+1,l+1 => rfl

theorem recSrc_cont (hχ : Continuous χ) : ∀ (i l : ℕ),Continuous (recSrc (n:=n) (M:=M) hν hε hs b0 H sc a τ z χ S0 i l)
  | 0,0 => hχ.smul continuous_const
  | 0,l+1 => ((grP U H a τ z 4).continuous.comp (rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ 0 l)).const_smul b0
  | i+1,0 => (ContinuousLinearMap.continuous _).comp (rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i 0)
  | i+1,l+1 => ((ContinuousLinearMap.continuous _).comp (rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ i (l+1))).add
      (((grP U H a τ z _).continuous.comp (rec_slab_cont _ _ _ _ _ _ _ _ _ _ hχ (i+1) l)).const_smul b0)

/-- **The cut reading of a recursion tensor** (growing.tex, proof of le:gr-identities): with
le:twoleg at `r-T` up to the time `nT`, the zero-time reading of `Z_{i,l}(r)` is at most
`A·brk(nT)` plus the window integral of its source. -/
theorem rec_read_cut (hn : 0<n) (hχ : Continuous χ) (i l : ℕ) (hsc : 0 ≤ sc i)
    {r T Th A : ℝ} (hT : 0 ≤ T) (hTh : n*T ≤ Th)
    (htw : TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l (r-T)) Th A)
    (s2 : Fin 2 → Fin (2*i+4)) (hs2 : Injective s2) (p : Fin 2 → Bool)
    (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k)) :
    ‖readML s2 hs2 (rdCol hν hε hs (fun _ => 0) p τm) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      A*brk n (n*T)+physRowConst ν*∫ u in (r-T)..r,‖recSrc (n:=n) (M:=M) hν hε hs b0 H sc a τ z χ S0 i l u‖ := by
  rw [recSlab_duh hν hε hs] at htw ⊢
  exact read_cut hν hε hs hn hsc (recSrc_cont hν hε hs b0 H sc a τ z χ S0 hχ i l) hT hTh htw s2 hs2 p τm hτm

end rec

end
end SlabHeat3D
