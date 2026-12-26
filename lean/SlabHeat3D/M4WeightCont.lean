import SlabHeat3D.M4DirLevelConc
import SlabHeat3D.M4RetNewest
import SlabHeat3D.M4IntervalEnergy

/-!
# M4: the weights of the level inequality are continuous in time

The interval energy step (`interval_energy`, input `hNc`) needs `r\mapsto N^{W(r_1-r)}(Z(r))` continuous
on the closed interval, across the corner `T_1` of the symbol. The weights of `level_slab` are finite
combinations, by matrix sums, products, transposes and blocks, of constant matrices and of the
position factors `c_i(t,x)`, `∂_xc_i(t,x)` at fixed `x`. For a piecewise smooth `c` (continuous, smooth
on each closed half-plane), `t\mapsto∂_xc(t,x)` is continuous: on each half-plane it is the
within-derivative of the smooth piece, continuous up to the corner, and the two closed pieces glue
(`cX_cont`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set Tensor
open scoped ContDiff

theorem cX_cont {T1 : ℝ} {c : ℝ × ℝ → ℝ} (hc : PieceSmooth T1 c) (x : ℝ) : Continuous fun t => cX c t x := by
  have hm : ∀ {S : Set (ℝ × ℝ)},UniqueDiffOn ℝ S → ContDiffOn ℝ ∞ c S → ∀ {A : Set ℝ},(∀ t ∈ A,∀ y,(t,y) ∈ S) →
      ContinuousOn (fun t => cX c t x) A := by
    intro S hS hcS A hA
    have h1 : ContinuousOn (fun t => pdW S c (0,1) (t,x)) A :=
      (pdW_smooth hS hcS (0,1)).continuousOn.comp (Continuous.prodMk continuous_id continuous_const).continuousOn
        fun t ht => hA t ht x
    exact h1.congr fun t ht => (slice_piece hS hcS (hA t ht) x).2.2.1
  have a := hm (half_le_unique T1) hc.2.1 (A:=Iic T1) fun t ht _ => ht
  have b := hm (half_ge_unique T1) hc.2.2 (A:=Ici T1) fun t ht _ => ht
  have := a.union_of_isClosed b isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at this
  exact continuousOn_univ.1 this

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem midK_cont {g : ℝ → ℝ → ℝ} (hg : ∀ x,Continuous fun t => g t x) (f : ℤ → Face M → ℝ) :
    Continuous fun t => midK n (g t) f :=
  continuous_pi fun _ => continuous_pi fun _ => (hg _).mul continuous_const

theorem posMul_cont {g : ℝ → ℝ → ℝ} (hg : ∀ x,Continuous fun t => g t x) :
    Continuous fun t => (posMul (n:=n) (M:=M) (g t)) :=
  Continuous.matrix_diagonal (continuous_pi fun _ => hg _)

theorem posJ_cont {g : ℝ → ℝ → ℝ} (hg : ∀ x,Continuous fun t => g t x) :
    Continuous fun t => (posJ (n:=n) (M:=M) (g t)) :=
  Continuous.matrix_fromBlocks (posMul_cont hg) continuous_const continuous_const (posMul_cont hg)

theorem realMat_cont (U : Matrix I I ℝ) {E O : ℝ → Matrix I I ℝ} (hE : Continuous E) (hO : Continuous O) :
    Continuous fun t => realMat U (E t) (O t) := by
  unfold realMat
  refine Continuous.matrix_fromBlocks ?_ ?_ ?_ ?_
  · exact (continuous_const.matrix_mul hE).matrix_mul continuous_const
  · exact continuous_const.matrix_mul hO
  · exact (hO.matrix_mul continuous_const).neg
  · exact ((continuous_const.matrix_mul hE).add (hE.matrix_mul continuous_const)).const_smul _

theorem physM_cont {P Q : ℝ → Matrix I I ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun t => physM (P t) (Q t) := by
  unfold physM
  exact Continuous.matrix_fromBlocks continuous_const (hP.const_smul _) (hP.matrix_transpose.const_smul _)
    ((hQ.add hQ.matrix_transpose).const_smul _).neg

theorem hcorr_cont (ν : ℝ) {g h : ℝ → ℝ → ℝ} (hg : ∀ x,Continuous fun t => g t x) (hh : ∀ x,Continuous fun t => h t x)
    (fE fO : ℤ → Face M → ℝ) : Continuous fun t => hcorr (n:=n) ν (g t) (h t) fE fO := by
  unfold hcorr
  have p := physM_cont (n:=n) (M:=M)
    (midK_cont (g:=fun t y => 1*clampF (g t) y) (fun y => continuous_const.mul (hg (max (-1) (min 2 y)))) (ndiff fE))
    (midK_cont (g:=fun t y => 1*clampF (h t) y) (fun y => continuous_const.mul (hh (max (-1) (min 2 y)))) (ndiff fO))
  refine Continuous.const_smul (Continuous.matrix_mul (Continuous.sub ?_ ?_) continuous_const) _
  · exact ((continuous_const.matrix_mul p).matrix_mul (continuous_const (y:=(Dm (n:=n) (M:=M) ν)))).matrix_mul
      (continuous_const (y:=(rotS : Matrix J J ℝ)))
  · exact (continuous_const (y:=(rotS : Matrix J J ℝ))).matrix_mul
      (((continuous_const (y:=(Dm (n:=n) (M:=M) ν))).matrix_mul p).matrix_mul (continuous_const (y:=(Dm (n:=n) (M:=M) ν))))

variable {ι : Type}

theorem symA_cont (U : Matrix I I ℝ) (ν : ℝ) (S : Finset ι) {T1 : ℝ} {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (fE fO : ι → ℤ → Face M → ℝ) :
    Continuous fun t => symA U ν S c d fE fO t := by
  unfold symA
  refine continuous_finset_sum _ fun i _ => ?_
  have cc : ∀ x,Continuous fun t => c i (t,x) := fun x =>
    (hc i).1.1.comp (Continuous.prodMk continuous_id continuous_const)
  have dc : ∀ x,Continuous fun t => d i (t,x) := fun x =>
    (hc i).2.1.comp (Continuous.prodMk continuous_id continuous_const)
  refine (realMat_cont U (midK_cont (fun x => cc x) _) (midK_cont (fun x => dc x) _)).add
    ((hcorr_cont ν (fun x => cX_cont (hc i).1 x) (fun x => cX_cont (hc i).2 x) _ _).const_smul _)

theorem phiW_cont (τ : ℝ) (S : Finset ι) {T1 : ℝ} {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (o : Option ({i // i ∈ S} × Bool)) (y : ℝ) :
    Continuous fun t => phiW τ S c d t o y := by
  rcases o with _|⟨p⟩
  · exact continuous_const
  · simp only [phiW,gB]
    split_ifs
    · exact continuous_const.mul (continuous_const.mul ((hc p.1.1).2.1.comp
        (Continuous.prodMk continuous_id continuous_const)))
    · exact continuous_const.mul (continuous_const.mul ((hc p.1.1).1.1.comp
        (Continuous.prodMk continuous_id continuous_const)))

/-- **The weights of `level_slab` are continuous in time**, across the corner `T_1`:
`S_s=\mathrm{sym}(1+τ(A(t)-C_nH_b+δ_bK))` and `S_n=S_s+n^{-1}\mathrm{sym}(K_c(t))` with
`K_c(t)=12b_0\sum_r\mathrm{posJ}(φ_{r_0}φ_{r_1}φ_{r_2})H_r`. -/
theorem slab_weights_cont (U : Matrix I I ℝ) (ν : ℝ) (S : Finset ι) {T1 : ℝ} {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (fE fO : ι → ℤ → Face M → ℝ)
    (τ Cn δb b0 : ℝ) (Hb K : Matrix J J ℝ) (Hr : (Fin 3 → Option ({i // i ∈ S} × Bool)) → Matrix J J ℝ) :
    let Ss := fun t => (1/2:ℝ) • ((1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • K))+
      (1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • K))ᵀ)
    Continuous Ss ∧ Continuous fun t => Ss t+(1/(n:ℝ)) • symP ((12*b0) • ∑ r,posJ (n:=n) (M:=M)
      (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r) := by
  intro Ss
  have hA := symA_cont U ν S hc fE fO
  have hSw : Continuous fun t => (1:Matrix J J ℝ)+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • K) :=
    continuous_const.add (((hA.sub continuous_const).add continuous_const).const_smul τ)
  have hS : Continuous Ss := ((hSw.add hSw.matrix_transpose).const_smul _)
  refine ⟨hS,hS.add (Continuous.const_smul ?_ _)⟩
  have hK : Continuous fun t => (12*b0) • ∑ r,posJ (n:=n) (M:=M)
      (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r :=
    Continuous.const_smul (continuous_finset_sum _ fun r _ => (posJ_cont fun x =>
      ((phiW_cont τ S hc (r 0) x).mul (phiW_cont τ S hc (r 1) x)).mul (phiW_cont τ S hc (r 2) x)).matrix_mul
        continuous_const) _
  unfold symP
  exact (hK.add hK.matrix_transpose).const_smul _

/-- **The weighted norm is continuous along the interval.** -/
theorem weighted_cont {j : ℕ} {W : ℝ → Matrix J J ℝ} (hW : Continuous W) {Z : ℝ → Ten J j} (hZ : Continuous Z)
    (a r1 : ℝ) (A : Set ℝ) :
    ContinuousOn (fun r => inner ℝ (prodOp (fun _ => a • W (r1-r)) (Z r)) (Z r)) A := by
  have hp : Continuous fun r => prodOp (fun _ : Fin j => a • W (r1-r)) :=
    prodOp_cont fun _ x y => (continuous_const.mul ((continuous_apply y).comp ((continuous_apply x).comp
      (hW.comp (continuous_const.sub continuous_id)))))
  exact ((hp.clm_apply hZ).inner hZ).continuousOn

end SlabHeat3D

namespace SlabHeat3D
open Finset Matrix EulerSum Set Tensor

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

theorem slabSum_cont (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P i : ℕ) :
    Continuous (slabSum hν hε hs b0 H sc a τ z χ S0 P i) := by
  unfold slabSum recSlab
  exact continuous_finset_sum _ fun l _ => FiniteMin.recZ_cont _ _ _ _ (hχ.smul continuous_const) i l

/-- **The input `hNc` of the interval step**: for continuous weights the weighted norms of the summed
tensors are continuous on any set. -/
theorem interval_hNc (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P m : ℕ) {Sn Ss : ℝ → Matrix J J ℝ}
    (hSn : Continuous Sn) (hSs : Continuous Ss) (r1 : ℝ) (A : Set ℝ) :
    ∀ i ∈ range (m+1),ContinuousOn (fun r => inner ℝ (prodOp (fun _ => facC i • if i < m then Sn (r1-r) else
      Ss (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) A := by
  intro i _
  by_cases h : i < m
  · simp only [h,if_true]
    exact weighted_cont hSn (slabSum_cont hν hε hs b0 H sc a τ z hχ S0 P i) _ r1 A
  · simp only [h,if_false]
    exact weighted_cont hSs (slabSum_cont hν hε hs b0 H sc a τ z hχ S0 P i) _ r1 A

end SlabHeat3D
