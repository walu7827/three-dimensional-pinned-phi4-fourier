import SlabHeat3D.M4RiseSharp

/-!
# M4: the equation of the summed trial tensors

technical.tex, `Z_i=∑_{l=0}^{P_*}Z_{i,l}`: summing the recursion over the insertion count,
`Z_0'=(n𝖢-s_0)Z_0+χS_0+b_0𝒫(Z_0-Z_{0,P_*})` and
`Z_{i+1}'=(n𝖢-s_{i+1})Z_{i+1}+nε𝖱Z_i+b_0𝒫(Z_{i+1}-Z_{i+1,P_*})`: each insertion feeds the next
count, and only the last one, `b_0𝒫Z_{i,P_*}`, has no successor ("removing the last insertion",
le:gr-sum).
-/

namespace SlabHeat3D
open Finset Matrix Tensor
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

section gen
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Summing a chain `f_{l+1}'=Af_{l+1}+g_{l+1}+b_0Pf_l` over `l≤P`. -/
theorem chain_sum_deriv (A Pc : V →L[ℝ] V) (b0 : ℝ) (f : ℕ → ℝ → V) (g : ℕ → V) (r : ℝ)
    (h0 : HasDerivAt (f 0) (A (f 0 r)+g 0) r)
    (hs : ∀ l,HasDerivAt (f (l+1)) (A (f (l+1) r)+g (l+1)+b0 • Pc (f l r)) r) (P : ℕ) :
    HasDerivAt (fun u => ∑ l ∈ range (P+1),f l u)
      (A (∑ l ∈ range (P+1),f l r)+∑ l ∈ range (P+1),g l+
        b0 • Pc (∑ l ∈ range (P+1),f l r-f P r)) r := by
  induction P with
  | zero =>
      simp only [zero_add,sum_range_one,sub_self,map_zero,smul_zero,add_zero]
      exact h0
  | succ P ih =>
      have e : (fun u => ∑ l ∈ range (P+1+1),f l u)=fun u => (∑ l ∈ range (P+1),f l u)+f (P+1) u := by
        funext u; rw [sum_range_succ]
      rw [e]
      convert ih.add (hs P) using 1
      rw [sum_range_succ,sum_range_succ,sum_range_succ,add_sub_cancel_right,map_add,map_add,map_sub,
        smul_sub]
      abel

end gen

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

variable (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
  {χ : ℝ → ℝ} (S0 : Ten (SlabCoord (Site n M)) 4)

/-- **The summed first level**: `Z_0'=(n𝖢-s_0)Z_0+χS_0+b_0𝒫(Z_0-Z_{0,P})`. -/
theorem slab_sum_first (hχ : Continuous χ) (P : ℕ) (r : ℝ) :
    HasDerivAt (slabSum hν hε hs b0 H sc a τ z χ S0 P 0)
      ((n:ℝ) • cSum (D)ᵀ (slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r)-sc 0 • slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r+
        χ r • S0+b0 • grP U H a τ z 4 (slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r-
          recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 P r)) r := by
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  obtain ⟨d0,ds⟩ := rec_slab_first U U⁻¹ ε b0 H sc a τ z S0 hχ r
  set A : Ten J 4 →L[ℝ] Ten J 4 := (n:ℝ) • cSum (D)ᵀ-sc 0 • 1
  have c := chain_sum_deriv A (grP U H a τ z 4) b0 (fun l => Z 0 l) (fun l => if l=0 then χ r • S0 else 0) r
    (by simpa [A,sub_eq_add_neg,add_assoc] using d0)
    (fun l => by simpa [A,sub_eq_add_neg,add_assoc] using ds l) P
  have sg : (∑ l ∈ range (P+1),if l=0 then χ r • S0 else 0)=χ r • S0 := by
    rw [sum_ite_eq' (range (P+1)) 0 (fun _ => χ r • S0),if_pos (by simp)]
  rw [sg] at c
  have : (fun u => ∑ l ∈ range (P+1),Z 0 l u)=slabSum hν hε hs b0 H sc a τ z χ S0 P 0 := rfl
  rw [this] at c
  convert c using 1

/-- **The summed higher levels**: `Z_{i+1}'=(n𝖢-s_{i+1})Z_{i+1}+nε𝖱Z_i+b_0𝒫(Z_{i+1}-Z_{i+1,P})`. -/
theorem slab_sum_next (hχ : Continuous χ) (P i : ℕ) (r : ℝ) :
    HasDerivAt (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1))
      ((n:ℝ) • cSum (D)ᵀ (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r)-
        sc (i+1) • slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r+
        ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        b0 • grP U H a τ z (2*(i+1)+4) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r-
          recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) P r)) r := by
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
  obtain ⟨d0,ds⟩ := rec_slab_next U U⁻¹ ε b0 H sc a τ z S0 hχ i r
  set A : Ten J (2*(i+1)+4) →L[ℝ] Ten J (2*(i+1)+4) := (n:ℝ) • cSum (D)ᵀ-sc (i+1) • 1
  have c := chain_sum_deriv A (grP U H a τ z (2*(i+1)+4)) b0 (fun l => Z (i+1) l)
    (fun l => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (Z i l r)) r
    (by simpa [A,sub_eq_add_neg,add_assoc] using d0)
    (fun l => by simpa [A,sub_eq_add_neg,add_assoc] using ds l) P
  have sg : (∑ l ∈ range (P+1),((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (Z i l r))=
      ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r) := by
    rw [← smul_sum,← map_sum]; rfl
  rw [sg] at c
  have : (fun u => ∑ l ∈ range (P+1),Z (i+1) l u)=slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) := rfl
  rw [this] at c
  convert c using 1

end
end SlabHeat3D
