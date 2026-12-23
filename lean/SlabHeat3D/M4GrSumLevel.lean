import SlabHeat3D.M4GrSumY
import SlabHeat3D.M4LevelSum

/-!
# M4: the level inequalities of le:gr-sum for the summed tensors

growing.tex, proof of le:gr-sum:
> For the summed tensors, the identity above holds with `Z_i` in place of `Z_{i,l}` and
> contains all cross terms between different insertion numbers. The work of the
> insertions at level `i` is `-A_i` up to `δ_1j_iN_i` by the last line of Lemma
> le:gr-loc, and the descent from level `i+1` is `A_i` up to the same error by the
> third line. … Since `A_i≥cj_iN_i`, the error `δ_1j_iN_i` is absorbed in `δ_1A_i`.
> Summing with weights `[(1-δ_1)/(1+δ_1)]^i∈[1/2,1]` and integrating in time gives
> the last display.

`sumZ_deriv`: `Z_i=∑_{l≤P}Z_{i,l}` solves `Z_i'=A_iZ_i+[src or R_{i-1}Z_{i-1}]+b_0𝒫_i(Z_i-Z_{i,P})`
(the insertions telescope, leaving the last one). `gr_sum_level`: from the inputs
(dissipation with damping `s_i`; insertion work `≤-(1-δ)A_i+η` (gr-loc last line, absorbed);
rise work `≤(1+δ)A_{i-1}+η` (gr-identities and gr-loc third line); input work `≤Cχ²+η`
(gr-identities last line); last insertion `|b_0⟨Z_i,𝒫Z_{i,P}⟩|≤η` (`gr_sum_first`)),
`½N_i'+s_iN_i+(1-δ)A_i≤(1+δ)A_{i-1}+𝟏_{i=0}Cχ²+3η`. `gr_sum_levels`: the last display
via `level_sum_bound`.
-/

namespace SlabHeat3D.FiniteMin
open Finset Set

variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) (src : ℝ → E 0) (P : ℕ)

/-- The summed tensor `Z_i=∑_{l≤P}Z_{i,l}`. -/
noncomputable def sumZ (i : ℕ) (r : ℝ) : E i := ∑ l ∈ range (P+1),recZ A Pc Rs b0 src i l r

theorem sumD_zero (r : ℝ) :
    ∑ l ∈ range (P+1),recD A Pc Rs b0 src 0 l r=
      A 0 (sumZ A Pc Rs b0 src P 0 r)+src r+b0 • Pc 0 (sumZ A Pc Rs b0 src P 0 r-recZ A Pc Rs b0 src 0 P r) := by
  have hA : A 0 (sumZ A Pc Rs b0 src P 0 r)=∑ l ∈ range P,A 0 (recZ A Pc Rs b0 src 0 (l+1) r)+
      A 0 (recZ A Pc Rs b0 src 0 0 r) := by
    rw [sumZ,map_sum,sum_range_succ']
  have hP : Pc 0 (sumZ A Pc Rs b0 src P 0 r-recZ A Pc Rs b0 src 0 P r)=∑ l ∈ range P,Pc 0 (recZ A Pc Rs b0 src 0 l r) := by
    rw [sumZ,sum_range_succ,add_sub_cancel_right,map_sum]
  rw [hA,hP,sum_range_succ']
  simp only [recD,sum_add_distrib,smul_sum]
  abel

theorem sumD_succ (i : ℕ) (r : ℝ) :
    ∑ l ∈ range (P+1),recD A Pc Rs b0 src (i+1) l r=
      A (i+1) (sumZ A Pc Rs b0 src P (i+1) r)+Rs i (sumZ A Pc Rs b0 src P i r)+
        b0 • Pc (i+1) (sumZ A Pc Rs b0 src P (i+1) r-recZ A Pc Rs b0 src (i+1) P r) := by
  have hA : A (i+1) (sumZ A Pc Rs b0 src P (i+1) r)=∑ l ∈ range P,A (i+1) (recZ A Pc Rs b0 src (i+1) (l+1) r)+
      A (i+1) (recZ A Pc Rs b0 src (i+1) 0 r) := by
    rw [sumZ,map_sum,sum_range_succ']
  have hR : Rs i (sumZ A Pc Rs b0 src P i r)=∑ l ∈ range P,Rs i (recZ A Pc Rs b0 src i (l+1) r)+
      Rs i (recZ A Pc Rs b0 src i 0 r) := by
    rw [sumZ,map_sum,sum_range_succ']
  have hP : Pc (i+1) (sumZ A Pc Rs b0 src P (i+1) r-recZ A Pc Rs b0 src (i+1) P r)=
      ∑ l ∈ range P,Pc (i+1) (recZ A Pc Rs b0 src (i+1) l r) := by
    rw [sumZ,sum_range_succ,add_sub_cancel_right,map_sum]
  rw [hA,hR,hP,sum_range_succ']
  simp only [recD,sum_add_distrib,smul_sum]
  abel

theorem sumZ_deriv {src : ℝ → E 0} (hs : Continuous src) (i : ℕ) (r : ℝ) :
    HasDerivAt (sumZ A Pc Rs b0 src P i) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r) r :=
  HasDerivAt.fun_sum fun l _ => recD_deriv A Pc Rs b0 hs i l r

/-- **The level inequality of le:gr-sum** for the summed tensors. -/
theorem gr_sum_level (s : ℕ → ℝ) (Aw : ℕ → ℝ → ℝ) (χ : ℝ → ℝ) {Cχ δ η : ℝ} (r : ℝ)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ -s i*‖v‖^2)
    (hsrc : inner ℝ (sumZ A Pc Rs b0 src P 0 r) (src r) ≤ Cχ*χ r^2+η)
    (hrise : ∀ i,inner ℝ (sumZ A Pc Rs b0 src P (i+1) r) (Rs i (sumZ A Pc Rs b0 src P i r)) ≤ (1+δ)*Aw i r+η)
    (hins : ∀ i,b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (sumZ A Pc Rs b0 src P i r)) ≤ -(1-δ)*Aw i r+η)
    (hlast : ∀ i,|b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (recZ A Pc Rs b0 src i P r))| ≤ η) (i : ℕ) :
    (2*inner ℝ (sumZ A Pc Rs b0 src P i r) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r))/2+
        s i*‖sumZ A Pc Rs b0 src P i r‖^2+(1-δ)*Aw i r ≤
      (1+δ)*(if i=0 then 0 else Aw (i-1) r)+(if i=0 then Cχ*χ r^2 else 0)+3*η := by
  rcases i with _|i
  · rw [sumD_zero]
    simp only [inner_add_right,inner_smul_right,map_sub,inner_sub_right,if_true]
    have := hdis 0 (sumZ A Pc Rs b0 src P 0 r)
    have := hins 0; have := hlast 0
    have := neg_abs_le (b0*inner ℝ (sumZ A Pc Rs b0 src P 0 r) (Pc 0 (recZ A Pc Rs b0 src 0 P r)))
    nlinarith
  · rw [sumD_succ]
    simp only [inner_add_right,inner_smul_right,map_sub,inner_sub_right,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    have := hdis (i+1) (sumZ A Pc Rs b0 src P (i+1) r)
    have := hins (i+1); have := hlast (i+1); have := hrise i
    have := neg_abs_le (b0*inner ℝ (sumZ A Pc Rs b0 src P (i+1) r) (Pc (i+1) (recZ A Pc Rs b0 src (i+1) P r)))
    nlinarith

/-- **le:gr-sum, the last display**: with the inputs of `gr_sum_level` on `[0,B]` and
weights `[(1-δ)/(1+δ)]^i≥1/2` for `i≤m`,
`∑_i(N_i(r)+2s_i∫_0^rN_i)≤4(C∫_0^rχ²+3(m+1)ηr)`. -/
theorem gr_sum_levels {src : ℝ → E 0} (hs : Continuous src) (s : ℕ → ℝ) (Aw : ℕ → ℝ → ℝ) (χ : ℝ → ℝ)
    {Cχ δ η B : ℝ} (m : ℕ) (hχ : Continuous χ) (hs0 : ∀ i,0 ≤ s i) (hA : ∀ i r,0 ≤ Aw i r)
    (hδ0 : 0 ≤ δ) (hδ1 : δ<1) (hη : 0 ≤ η) (hw : ∀ i ≤ m,1/2 ≤ ((1-δ)/(1+δ))^i)
    (hdis : ∀ i (v : E i),inner ℝ v (A i v) ≤ -s i*‖v‖^2)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (sumZ A Pc Rs b0 src P 0 r) (src r) ≤ Cχ*χ r^2+η)
    (hrise : ∀ r ∈ Icc 0 B,∀ i,inner ℝ (sumZ A Pc Rs b0 src P (i+1) r) (Rs i (sumZ A Pc Rs b0 src P i r)) ≤
      (1+δ)*Aw i r+η)
    (hins : ∀ r ∈ Icc 0 B,∀ i,b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (sumZ A Pc Rs b0 src P i r)) ≤
      -(1-δ)*Aw i r+η)
    (hlast : ∀ r ∈ Icc 0 B,∀ i,|b0*inner ℝ (sumZ A Pc Rs b0 src P i r) (Pc i (recZ A Pc Rs b0 src i P r))| ≤ η) :
    ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),(‖sumZ A Pc Rs b0 src P i r‖^2+2*s i*∫ u in (0)..r,‖sumZ A Pc Rs b0 src P i u‖^2) ≤
      4*(Cχ*(∫ u in (0)..r,χ u^2)+(m+1)*(3*η)*r) := by
  refine level_sum_bound m (fun i r => ‖sumZ A Pc Rs b0 src P i r‖^2)
    (fun i r => 2*inner ℝ (sumZ A Pc Rs b0 src P i r) (∑ l ∈ range (P+1),recD A Pc Rs b0 src i l r)) Aw s χ
    (fun i r => (sumZ_deriv A Pc Rs b0 P hs i r).norm_sq) (fun i => ?_) hA (fun i r => sq_nonneg _) hs0 hχ hδ0 hδ1
    (by linarith) hw (fun i _ r hr => gr_sum_level A Pc Rs b0 src P s Aw χ r hdis (hsrc r hr) (hrise r hr)
      (hins r hr) (hlast r hr) i)
  simp [sumZ,recZ_zero]

end SlabHeat3D.FiniteMin
