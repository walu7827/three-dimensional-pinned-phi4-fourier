import SlabHeat3D.M4DirLevels
import SlabHeat3D.M4DirSumODE

/-!
# M4, pr:dir-energy: the energy derivative on the slab recursion

directional.tex, proof of pr:dir-energy: "use on `[r_0',r_1]` the weight of le:dir-strict at remaining
time `t=r_1-r`, with `\mathcal H(r)=\sum_i⟨\mathcal S_{j_i}(r_1-r)⟩_{Z_i(r)}`. Differentiate with
eq:dir-sum." For the slab recursion (`slabSum`, generator `n\mathsf C-s_i`, insertion `\mathcal P`,
rise `nε\mathsf R`), `\mathcal H` is differentiable and, under the one-level inequalities
(`level_energy`), the source bound and the last-insertion bound,
`\mathcal H'\le-ξ\sum_ij_iN_i+c+(2m+3)η` (`dir_energy_slab`): `wEnergy_deriv`, `sumZ_deriv` and
`dir_levels`.
-/

namespace SlabHeat3D
open Matrix Finset FiniteMin Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "J" => SlabCoord (Site n M)

/-- The generator `n\mathsf C-s_i` of the slab recursion. -/
def slabA (V : Matrix (Site n M) (Site n M) ℝ) (sc : ℕ → ℝ) (i : ℕ) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4) :=
  (n:ℝ) • cSum (energyDriftMatrix V)ᵀ-sc i • 1

/-- The insertion `\mathcal P_{j_i}` of the slab recursion. -/
def slabPc (V : Matrix (Site n M) (Site n M) ℝ) (H : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (i : ℕ) : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4) := grP V H a τ z (2*i+4)

/-- The rise `nε\mathsf R_{j_i}` of the slab recursion. -/
def slabRs (Ainv : Matrix (Site n M) (Site n M) ℝ) (ε : ℝ) (i : ℕ) : Ten J (2*i+4) →L[ℝ] Ten J (2*(i+1)+4) :=
  ((n:ℝ)*ε) • riseL Ainv (2*i+3)

theorem slabSum_eq (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (P i : ℕ) (r : ℝ) :
    slabSum hν hε hs b0 H sc a τ z χ S0 P i r=
      sumZ (E:=fun i => Ten J (2*i+4)) (slabA U sc) (slabPc U H a τ z) (slabRs U⁻¹ ε) b0
        (fun r => χ r • S0) P i r := rfl

/-- **The energy derivative on the slab recursion.** -/
theorem dir_energy_slab (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P m : ℕ)
    (Sw : ℕ → ℝ → Matrix J J ℝ) (S' : ℕ → Matrix J J ℝ) (r1 r : ℝ)
    (hSd : ∀ i,EDeriv (Sw i) (S' i) (r1-r)) (hsym : ∀ i,(Sw i (r1-r))ᵀ=Sw i (r1-r))
    (jN : ℕ → ℝ) {ξ c η : ℝ}
    (hmain : ∀ i ≤ m,
      -∑ h,wLeg (Sw i (r1-r)) h (S' i) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        (2*inner ℝ (prodOp (fun _ => Sw i (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            (slabA U sc i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
          2*b0*inner ℝ (prodOp (fun _ => Sw i (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            (slabPc U H a τ z i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)))+
        (ite (i < m) (2*inner ℝ (prodOp (fun _ => Sw (i+1) (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r))
          (slabRs U⁻¹ ε i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))) 0) ≤ -ξ*jN i+η)
    (hsrc : 2*inner ℝ (prodOp (fun _ => Sw 0 (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r)) (χ r • S0) ≤ c+η)
    (hlast : ∀ i ≤ m,|2*b0*inner ℝ (prodOp (fun _ => Sw i (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
      (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))| ≤ η) :
    ∃ H',HasDerivAt (fun r => ∑ i ∈ range (m+1),inner ℝ (prodOp (fun _ => Sw i (r1-r))
        (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) H' r ∧
      H' ≤ -ξ*∑ i ∈ range (m+1),jN i+c+(2*(m+1)+1)*η := by
  have hsrc' : Continuous (fun r => χ r • S0) := hχ.smul continuous_const
  set A := slabA U sc
  set Pc := slabPc U H a τ z
  set Rs := slabRs U⁻¹ ε
  have hd : ∀ i,HasDerivAt (fun r => inner ℝ (prodOp (fun _ => Sw i (r1-r))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
      (-∑ h,wLeg (Sw i (r1-r)) h (S' i) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
        2*inner ℝ (prodOp (fun _ => Sw i (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
          (∑ l ∈ range (P+1),recD (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 (fun r => χ r • S0) i l r)) r :=
    fun i => wEnergy_deriv (hSd i) (hsym i) (sumZ_deriv A Pc Rs b0 P hsrc' i r)
  refine ⟨_,HasDerivAt.fun_sum (u:=range (m+1)) fun i _ => hd i,?_⟩
  exact dir_levels (E:=fun i => Ten J (2*i+4)) A Pc Rs b0 (fun r => χ r • S0) P
    (fun i => prodOp (fun _ => Sw i (r1-r)))
    (fun i => ∑ h,wLeg (Sw i (r1-r)) h (S' i) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) jN r m hmain hsrc hlast

end
end SlabHeat3D
