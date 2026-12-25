import SlabHeat3D.M4DirLevelKc
import SlabHeat3D.M4DirLevelCorr
import SlabHeat3D.M4DirLevelFull
import SlabHeat3D.M4DirSmall
import SlabHeat3D.M4FaceThird
import SlabHeat3D.M4RetLine1W
import SlabHeat3D.M4Ret2TranC
import SlabHeat3D.M4DirSnBd
import SlabHeat3D.M4DirFaceF
import SlabHeat3D.M4DirFacePay
import SlabHeat3D.M4DirChoice

/-!
# M4, pr:dir-energy: small facts for the substitution on one level

* `gW_HmC_vec`: the second-line operators `H_r=\mathrm{HmC}(c_3(g_r))` are bounded by
  `G_H=T(G/ν^2)^3/(2ν)` (`HmC_c3_vec` with `gW_ok`).
* `phi3_ok`: the triple products `φ_r=φ_{r_0}φ_{r_1}φ_{r_2}` are `3G^2L`-Lipschitz and bounded by `G^3`.
* `wLeg_smul_mono`, `inner_legOp_mono`: monotonicity of the leg forms in the coefficient and the matrix.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι : Type}

/-- **The second-line operators are bounded.** -/
theorem gW_HmC_vec {n M : ℕ} [NeZero M] {ν : ℝ} (p : 0<ν) (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ)) {G : ℝ}
    (hW : ∀ r : Fin 3 → Option ({i // i ∈ S} × Bool),WtOK ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) G)
    (hfl : ∀ r s k,gW ν S (fun i => TE i) (fun i => TO i) r (!s) (-k)=gW ν S (fun i => TE i) (fun i => TO i) r s k)
    {T : ℝ} (hT : 0 ≤ T) (r : Fin 3 → Option ({i // i ∈ S} × Bool)) (v : SlabCoord (Site n M) → ℝ) :
    ∑ x,(HmC (n:=n) (M:=M) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T) *ᵥ v) x^2 ≤
      (T*(G*(1/ν^2))^3/(2*ν))^2*∑ x,v x^2 :=
  HmC_c3_vec p (fun l s k => by simp only [rcw,hfl,Complex.conj_ofReal]) (hW r).nonneg
    (fun l b k => rcw_bound ((hW r).bound l b) k) hT v

/-- **The triple products of the position factors.** -/
theorem phi3_ok (S : Finset ι) {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) :
    ∃ L G : ℝ,0 ≤ L ∧ 0 ≤ G ∧ ∀ t ∈ Set.Icc 0 T0,∀ τ ∈ Set.Icc (0:ℝ) 1,∀ r : Fin 3 → Option ({i // i ∈ S} × Bool),
      (∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,
        |phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x-
          (phiW τ S c d t (r 0) y*phiW τ S c d t (r 1) y*phiW τ S c d t (r 2) y)| ≤ (3*G^2*L)*|x-y|) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1,|phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x| ≤ G^3) := by
  obtain ⟨L,G,hL,hG,h⟩ := phiW_ok S T0 hc
  refine ⟨L,G,hL,hG,fun t ht τ hτ r => ⟨fun x hx y hy => ?_,fun x hx => ?_⟩⟩
  · have := lip3 hG ((h t ht τ hτ (r 0)).1 x hx y hy) ((h t ht τ hτ (r 1)).1 x hx y hy)
      ((h t ht τ hτ (r 2)).1 x hx y hy) ((h t ht τ hτ (r 0)).2 x hx) ((h t ht τ hτ (r 1)).2 x hx)
      ((h t ht τ hτ (r 1)).2 y hy) ((h t ht τ hτ (r 2)).2 y hy)
    simpa only [mul_assoc] using this
  · rw [abs_mul,abs_mul]
    have a0 := (h t ht τ hτ (r 0)).2 x hx
    have a1 := (h t ht τ hτ (r 1)).2 x hx
    have a2 := (h t ht τ hτ (r 2)).2 x hx
    calc |phiW τ S c d t (r 0) x| * |phiW τ S c d t (r 1) x| * |phiW τ S c d t (r 2) x| ≤ G*G*G :=
          mul_le_mul (mul_le_mul a0 a1 (abs_nonneg _) hG) a2 (abs_nonneg _) (by positivity)
      _ = G^3 := by ring

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- A leg form of a positive matrix is nonnegative. -/
theorem wLeg_nonneg {j : ℕ} {S W : Matrix J J ℝ} (hS : S.PosSemidef) (hW : ∀ y,0 ≤ bil W y y) (h : Fin j)
    (Z : Ten J j) : 0 ≤ wLeg S h W Z := by
  have := wLeg_mono_bil hS (X:=0) (P:=W) (fun y => by simpa [bil] using hW y) h Z
  have e : wLeg S h (0 : Matrix J J ℝ) Z=0 := by
    have := wLeg_smul S h 0 (0 : Matrix J J ℝ) Z
    simpa using this
  linarith

/-- **Monotonicity in the coefficient** of a positive matrix, summed over the legs. -/
theorem wLeg_smul_mono {j : ℕ} {S W : Matrix J J ℝ} (hS : S.PosSemidef) (hW : ∀ y,0 ≤ bil W y y) {a a' : ℝ}
    (ha : a ≤ a') (Z : Ten J j) : ∑ h,wLeg S h (a • W) Z ≤ ∑ h,wLeg S h (a' • W) Z := by
  refine sum_le_sum fun h _ => ?_
  rw [wLeg_smul,wLeg_smul]
  exact mul_le_mul_of_nonneg_right ha (wLeg_nonneg hS hW h Z)

/-- The leg form with the unit weight is `⟨X_hZ,Z⟩`. -/
theorem wLeg_one_eq {j : ℕ} (h : Fin j) (X : Matrix J J ℝ) (Z : Ten J j) :
    wLeg 1 h X Z=inner ℝ (legOp X h Z) Z := by
  unfold wLeg
  have e : Function.update (fun _ : Fin j => (1 : Matrix J J ℝ)) h 1=fun _ => 1 := by
    funext a; by_cases ha : a=h
    · subst ha; simp
    · simp [Function.update,ha]
  rw [e,prodOp_ones]

/-- **Monotonicity of `⟨X_hZ,Z⟩` in `X`.** -/
theorem inner_legOp_mono {j : ℕ} {X P : Matrix J J ℝ} (hXP : ∀ y,bil X y y ≤ bil P y y) (h : Fin j) (Z : Ten J j) :
    inner ℝ (legOp X h Z) Z ≤ inner ℝ (legOp P h Z) Z := by
  rw [← wLeg_one_eq,← wLeg_one_eq]
  exact wLeg_mono_bil Matrix.PosSemidef.one hXP h Z

end SlabHeat3D
