import SlabHeat3D.Bonded.ModeGeneric

/-! # M3, Lemma st-symbol: `V(ε)-V(0)=O_end(ε)`

Paper (proof of Lemma st-symbol): "Its restriction to the slab differs
from `f(P)` by an end-bounded matrix with end-bounded derivative … the end
bound on the first derivative gives the claim."

The `ε`-change `D=(N₃H)(ε)-(N₃H)(0)` is end-comparable with constant
`O(ε)` (`dn3Fam_comparable`) and banded with constant `O(ε)`
(`eps_banded`); its column limit is the difference of the two column
limits, hence a normal convolution, even. The generic mode reduction
(`gen_mode_end`) then bounds `V_k(ε)-V_k(0)` by `ε` times the end form.
-/

namespace SlabHeat3D.Bonded
open Finset Matrix Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]
variable {ν g : ℝ} (hν : 0<ν) (hg : 0≤g)
local notation "a" => slabDecayRate ν g

theorem realBlock_sub {n : ℕ} (A B : Matrix (Site n M) (Site n M) ℝ) (k : Face M) :
    realBlock (A-B) k=realBlock A k-realBlock B k := by
  ext l j
  simp only [realBlock,modeBlock,Matrix.sub_apply,Complex.ofReal_sub,sub_mul,sum_sub_distrib,Complex.sub_re]

theorem reflMat_sub {c₁ c₂ : ℤ → ℝ} (h₁ : Summable fun m => |c₁ m|) (h₂ : Summable fun m => |c₂ m|)
    (N : ℕ) [NeZero N] : reflMat (c₁-c₂) N=reflMat c₁ N-reflMat c₂ N := by
  have s₁ : Summable c₁ := h₁.of_abs
  have s₂ : Summable c₂ := h₂.of_abs
  have hN : (2*(N:ℤ))≠0 := by have := NeZero.ne N; omega
  ext i j
  simp only [reflMat,Matrix.sub_apply,Pi.sub_apply]
  have t (c : ℤ → ℝ) (hc : Summable c) : Summable fun m : ℤ => c ((i:ℤ)-j+2*N*m)+c ((i:ℤ)+j+1+2*N*m) :=
    (summable_shift hc _ hN).add (summable_shift hc _ hN)
  rw [← (t c₁ s₁).tsum_sub (t c₂ s₂)]
  congr 1; funext m; ring

/-- The constant of the `ε`-banded bound of `D`. -/
def dEntryConst (ν g : ℝ) : ℝ :=
  epsConst ν g*(2*stiffW ν g)*geomQ (slabDecayRate ν g/2/2)+
    3/ν^2*(slabGreenBound ν g+1)*epsConst ν g*geomQ (slabDecayRate ν g/2/2)

include hν hg in
theorem dEntryConst_nonneg : 0≤dEntryConst ν g := by
  have := epsConst_nonneg hν hg; have := stiffW_nonneg hν hg; have := slab_green_bound_pos hν hg
  have := slab_decay_pos hν hg
  unfold dEntryConst geomQ; positivity

include hν hg in
/-- **`D` is banded with an `ε` factor.** -/
theorem dn3_entry {ε : ℝ} (he : 0≤ε) (hsm : ε*n3W ν g≤1/2) (n : ℕ) (i k : Site n M) :
    |dn3Fam M ν g ε n i k|≤ε*dEntryConst ν g*Real.exp (-(a/768)*slabDistance i k) := by
  have a0 := slab_decay_pos hν hg
  have cE := epsConst_nonneg hν hg
  have S0 := stiffW_nonneg hν hg
  have N0 : 0≤3/ν^2*(slabGreenBound ν g+1) := by have := slab_green_bound_pos hν hg; positivity
  obtain ⟨-,bN,bH⟩ := eps_banded (n:=n) (M:=M) hν hg he hsm
  have e : dn3Fam M ν g ε n=(SlabHeat3D.gibbsN3 n M ν g ε-SlabHeat3D.gibbsN3 n M ν g 0)*exactStiffness n M ν g ε+
      SlabHeat3D.gibbsN3 n M ν g 0*(exactStiffness n M ν g ε-exactStiffness n M ν g 0) := by
    unfold dn3Fam n3Stiff; exact prod_diff _ _ _ _
  have t1 := bN.mul (banded_stiff (n:=n) (M:=M) hν hg ε he hsm |>.mono le_rfl (by linarith))
    (by positivity) (mul_nonneg he cE) (by positivity)
  have t2 := (banded_n3 (n:=n) (M:=M) hν hg 0 le_rfl |>.mono le_rfl (by linarith)).mul bH
    (by positivity) N0 (mul_nonneg he cE)
  have := ((t1.add t2).mono (le_of_eq (show _=ε*dEntryConst ν g by unfold dEntryConst; ring))
    (by linarith : a/768≤a/2/2)) i k
  rw [e]; exact this

section Fixed
variable {ε : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1) (hsm : ε*n3W ν g≤1/2)

include hν hg he hsm in
/-- The column limit of `D` is the difference of the column limits. -/
theorem famLim_dn3 (z : ℤ) (x : Face M) (w : ℤ) (y : Face M) :
    famLim (dn3Fam M ν g ε) z x w y=famLim (n3StiffFam M ν g ε) z x w y-famLim (n3StiffFam M ν g 0) z x w y := by
  have a0 := slab_decay_pos hν hg
  have P0 := productConst_nonneg hν hg
  have hs0 : (0:ℝ)*n3W ν g≤1/2 := by simp
  obtain ⟨c,c0,hc⟩ := dn3Fam_comparable (M:=M) hν hg
  have tD := fam_tendsto (hc he hsm) (mul_nonneg he.1 c0) (by positivity) (by positivity) z x w y
  have t1 := fam_tendsto (n3StiffFam_comparable hν hg he.1 hsm) P0 (by positivity) (by positivity) z x w y
  have t0 := fam_tendsto (n3StiffFam_comparable hν hg le_rfl hs0) P0 (by positivity) (by positivity) z x w y
  exact tendsto_nhds_unique tD (t1.sub t0)

include hν hg he hsm in
theorem dn3_kernel (z : ℤ) (x : Face M) (w : ℤ) (y : Face M) :
    famLim (dn3Fam M ν g ε) z x w y=famLim (dn3Fam M ν g ε) (z-w) x 0 y := by
  have hs0 : (0:ℝ)*n3W ν g≤1/2 := by simp
  rw [famLim_dn3 hν hg he hsm,famLim_dn3 hν hg he hsm,
    (column_n3stiff_kernel hν hg he.1 hsm z x w y).1,(column_n3stiff_kernel hν hg le_rfl hs0 z x w y).1]

include hν hg he hsm in
theorem dn3_even (m : ℤ) (y : Face M) :
    famLim (dn3Fam M ν g ε) (-m) 0 0 y=famLim (dn3Fam M ν g ε) m 0 0 y := by
  have hs0 : (0:ℝ)*n3W ν g≤1/2 := by simp
  have k1 := (column_n3stiff_kernel hν hg he.1 hsm (M:=M) m 0 0 y).2
  have k0 := (column_n3stiff_kernel hν hg le_rfl hs0 (M:=M) m 0 0 y).2
  simp only [sub_zero] at k1 k0
  rw [famLim_dn3 hν hg he hsm,famLim_dn3 hν hg he hsm,k1,k0]

include hν hg he hsm in
theorem famKernel_dn3 (k : Face M) :
    famKernel (dn3Fam M ν g ε) k=modeKernel M ν g ε k-modeKernel M ν g 0 k := by
  funext m
  simp only [famKernel,modeKernel,Pi.sub_apply,famLim_dn3 hν hg he hsm,Complex.ofReal_sub,sub_mul,
    sum_sub_distrib,Complex.sub_re]
end Fixed

/-- The constant of `V(ε)-V(0)`. -/
def modeVLipConst (ν g c : ℝ) : ℝ := genVConst c (dEntryConst ν g) (slabDecayRate ν g/768)

include hν hg in
/-- **Lemma st-symbol, `V=V(0)+O_end(ε)`**: in each real mode,
`|V_k(ε)-V_k(0)|≤εC(e^{-s(l+j)}+e^{-s(2n-l-j)})`, `s=a/3072`, uniformly in
the slab, the period, the mode and `0≤ε≤1` small. -/
theorem modeV_lip_unif : ∃ C,0≤C ∧ ∀ (M : ℕ) [NeZero M],∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    ∀ (n : ℕ) (k : Face M) (l j : Fin (n+1)),
      |modeV n M ν g ε k l j-modeV n M ν g 0 k l j|≤ε*C*endForm (slabDecayRate ν g/3072) n l j := by
  obtain ⟨c,c0,hc⟩ := dn3Fam_comparable_unif hν hg
  have a0 := slab_decay_pos hν hg
  have B0 := dEntryConst_nonneg hν hg
  have Q0 : 0≤genQ (a/768) := by unfold genQ; positivity
  have gz : 0≤geomZ (a/768/2) := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨modeVLipConst ν g c,by unfold modeVLipConst genVConst; positivity,fun M _ {ε} he hsm n k l j => ?_⟩
  have he0 := he.1
  have hs0 : (0:ℝ)*n3W ν g≤1/2 := by simp
  have t := gen_mode_end (F:=dn3Fam M ν g ε) (hc M he hsm) (mul_nonneg he0 c0) (mul_nonneg he0 B0)
    (by positivity : 0<a/768) (fun n i k => (dn3_entry hν hg he0 hsm n i k).trans_eq (by ring))
    (dn3_kernel hν hg he hsm) k l j
  have e : modeV n M ν g ε k-modeV n M ν g 0 k=realBlock (dn3Fam M ν g ε n) k-
      reflMat (famKernel (dn3Fam M ν g ε) k) (n+1) := by
    unfold modeV
    rw [← reflMat_modeSymbol hν hg he0 hsm,← reflMat_modeSymbol hν hg le_rfl hs0,famKernel_dn3 hν hg he hsm,
      reflMat_sub (modeKernel_summable hν hg he0 hsm k) (modeKernel_summable hν hg le_rfl hs0 k)]
    unfold dn3Fam; rw [realBlock_sub]; abel
  have e' := congrFun (congrFun e l) j
  simp only [Matrix.sub_apply] at e'
  rw [e']
  refine t.trans (le_of_eq ?_)
  rw [show a/768/4=a/3072 by ring]
  unfold modeVLipConst genVConst; ring

include hν hg in
theorem modeV_lip : ∃ C,0≤C ∧ ∀ {ε : ℝ},ε ∈ Set.Icc (0:ℝ) 1 → ε*n3W ν g≤1/2 →
    ∀ (n : ℕ) (k : Face M) (l j : Fin (n+1)),
      |modeV n M ν g ε k l j-modeV n M ν g 0 k l j|≤ε*C*endForm (slabDecayRate ν g/3072) n l j := by
  obtain ⟨c,c0,h⟩ := modeV_lip_unif hν hg
  exact ⟨c,c0,h M⟩

end
end SlabHeat3D.Bonded
