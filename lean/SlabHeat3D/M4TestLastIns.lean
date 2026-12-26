import SlabHeat3D.M4LastInsEta
import SlabHeat3D.M4CoarseY
import SlabHeat3D.M4DirSlabLevels

/-!
# M4: the last insertion of the test on one slab

growing.tex, le:gr-sum: `\sup_i‖b_0\mathcal P_{j_i}Z_{i,P_*}‖\le e^{-cP_*}`. The first bound of
le:gr-sum on the slab (`slab_coarse_Y`) gives `\sum_l4^l‖w_iZ_{i,l}(r)‖^2\le Y` with
`Y=(a'/b')(e^{b'B}-1)`, and `last_ins_le` turns it, with the insertion bound `‖\mathcal PZ_{i,l}‖\le
p‖Z_{i,l}‖+q` along the recursion, into the bound of the input `hη4` of `slab_energy_iter`:
`|2b_0⟨(c_iW)^{⊗}Z_i,\mathcal PZ_{i,P}⟩|\le4b_0σ^{j_i}(p2^{-P}Y+\sqrt Y w_iq)` (`test_last_ins`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

include hν hε hs in
/-- **The last insertion of the test**, input `hη4` of `slab_energy_iter`. -/
theorem test_last_ins (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (hχ : Continuous χ) (S0 : Ten J 4) (m P : ℕ) {B c1 γ E p q σ : ℝ}
    (hb : 0 ≤ b0) (hsc : ∀ i,0 ≤ sc i) (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc1 : 0 ≤ c1) (hB : 0 ≤ B)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (scRec hν hε hs b0 H sc a τ z χ S0 0 0 r) (facW 0 • (χ r • S0)) ≤ c1)
    (hE : ∀ r ∈ Icc 0 B,∀ i < m,∀ l ≤ P,∃ G : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4),(∀ v,‖G v‖ ≤ γ*‖v‖) ∧
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)+
        b0 • G (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ E)
    (hP : ∀ r ∈ Icc 0 B,∀ i ≤ m,∀ l ≤ P,‖grP U H a τ z (2*i+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      p*‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+q) :
    let a' := 2*c1+((m+1)*(P+1)*4^P)*(2*(facW m^2*E^2/2)+b0*(facW m*q)^2)
    let b' := 2*(b0*γ+1/2)+5*(b0*p)+b0+1
    ∀ r ∈ Icc 0 B,∀ i ≤ m,∀ W : Matrix J J ℝ,‖W‖ ≤ σ →
      |2*b0*inner ℝ (prodOp (fun _ => facC i • W) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))| ≤
      4*b0*σ^(2*i+4)*(p*((2:ℝ)^(-(P:ℤ))*(a'/b'*(Real.exp (b'*B)-1)))+
        Real.sqrt (a'/b'*(Real.exp (b'*B)-1))*(facW i*q)) := by
  intro a' b' r hr i hi W hW
  have hY := (slab_coarse_Y hν hε hs hn b0 H sc a τ z χ hχ S0 m P hb hsc hγ hp hq hc1 hsrc hE
    (fun r hr i hi l hl => hP r hr i hi l hl.le)).1 r hr
  have hb' : 0 < b' := by simp only [b']; positivity
  have ha' : 0 ≤ a' := by simp only [a']; positivity
  have hmono : a'/b'*(Real.exp (b'*r)-1) ≤ a'/b'*(Real.exp (b'*B)-1) := by
    have : Real.exp (b'*r) ≤ Real.exp (b'*B) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 hb'.le)
    have : 0 ≤ a'/b' := div_nonneg ha' hb'.le
    nlinarith
  have hYi : ∑ l ∈ range (P+1),(4:ℝ)^l*‖facW i • recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖^2 ≤
      a'/b'*(Real.exp (b'*B)-1) := by
    refine le_trans ?_ (hY.trans hmono)
    have := single_le_sum (f:=fun i' => ∑ l ∈ range (P+1),(4:ℝ)^l*‖scRec hν hε hs b0 H sc a τ z χ S0 i' l r‖^2)
      (fun i' _ => sum_nonneg fun l _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hi))
    simpa only [scRec] using this
  exact last_ins_le (fun l => recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r) (slabPc U H a τ z i) W
    (facW_pos i).le (facC_pow i) hb hW hp hq hYi (hP r hr i hi P le_rfl)

end
end SlabHeat3D
