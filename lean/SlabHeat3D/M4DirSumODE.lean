import SlabHeat3D.M4RiseSharp
import SlabHeat3D.M4RecDeriv

/-!
# M4, eq:dir-sum: the summed recursion

directional.tex, eq:dir-sum: "Summing the recursion over `l` gives
`Z_i'=n\mathsf C_{j_i}Z_i-s_iZ_i+b_0\mathcal P_{j_i}Z_i+I_i+e_i`, `I_0=…χ…`, `I_i=nε\mathsf R_{j_{i-1}}Z_{i-1}`,
with `‖e_i‖\le η_*`." For `Z_i=\sum_{l\le P}Z_{i,l}` (`slabSum`) the derivative is exactly
`(n\mathsf C-s_i)Z_i+b_0\mathcal PZ_i+I_i-b_0\mathcal PZ_{i,P}`: the error `e_i=-b_0\mathcal PZ_{i,P}` is the
last insertion (`slab_sum_deriv`), bounded by the second line of le:gr-sum.
-/

namespace SlabHeat3D
open Matrix Finset FiniteMin Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

theorem sum_if_shift {V : Type*} [AddCommMonoid V] (A : V) (g : ℕ → V) (P : ℕ) :
    ∑ l ∈ range (P+1),(if l=0 then A else g (l-1))=A+∑ l ∈ range P,g l := by
  rw [sum_range_succ',add_comm]; simp

/-- **eq:dir-sum, level `0`.** -/
theorem slab_sum_deriv0 (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4) (P : ℕ) (r : ℝ) :
    HasDerivAt (slabSum hν hε hs b0 H sc a τ z χ S0 P 0)
      ((n:ℝ) • cSum (energyDriftMatrix U)ᵀ (slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r)-
        sc 0 • slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r+b0 • grP U H a τ z 4 (slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r)+
        χ r • S0-b0 • grP U H a τ z 4 (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 P r)) r := by
  have h := rec_slab_first U U⁻¹ ε b0 H sc a τ z S0 hχ r
  unfold slabSum
  have hd : HasDerivAt (fun r => ∑ l ∈ range (P+1),recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 l r)
      (∑ l ∈ range (P+1),((n:ℝ) • cSum (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 l r)-
        sc 0 • recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 l r+
        (if l=0 then χ r • S0 else b0 • grP U H a τ z 4 (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 (l-1) r)))) r := by
    refine HasDerivAt.fun_sum fun l _ => ?_
    cases l with
    | zero => simpa using h.1
    | succ l => simpa using h.2 l
  convert hd using 1
  rw [sum_add_distrib,sum_sub_distrib,
    sum_if_shift (χ r • S0) (fun l => b0 • grP U H a τ z 4 (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 l r))]
  simp only [map_sum,← smul_sum]
  rw [sum_range_succ (fun l => grP U H a τ z 4 (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 l r)) P,smul_add]
  abel

/-- **eq:dir-sum, level `i+1`.** -/
theorem slab_sum_deriv (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4) (P i : ℕ) (r : ℝ) :
    HasDerivAt (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1))
      ((n:ℝ) • cSum (energyDriftMatrix U)ᵀ (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r)-
        sc (i+1) • slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r+
        b0 • grP U H a τ z (2*(i+1)+4) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r)+
        ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)-
        b0 • grP U H a τ z (2*(i+1)+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) P r)) r := by
  have h := rec_slab_next U U⁻¹ ε b0 H sc a τ z S0 hχ i r
  unfold slabSum
  have hd : HasDerivAt (fun r => ∑ l ∈ range (P+1),recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)
      (∑ l ∈ range (P+1),((n:ℝ) • cSum (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)-
        sc (i+1) • recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r+
        ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)+
        (if l=0 then 0 else b0 • grP U H a τ z (2*(i+1)+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) (l-1) r)))) r := by
    refine HasDerivAt.fun_sum fun l _ => ?_
    cases l with
    | zero => simpa using h.1
    | succ l => simpa using h.2 l
  convert hd using 1
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,
    sum_if_shift 0 (fun l => b0 • grP U H a τ z (2*(i+1)+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))]
  simp only [map_sum,← smul_sum]
  rw [sum_range_succ (fun l => grP U H a τ z (2*(i+1)+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)) P,smul_add]
  abel

end
end SlabHeat3D
