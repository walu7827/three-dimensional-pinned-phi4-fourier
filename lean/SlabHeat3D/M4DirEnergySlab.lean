import SlabHeat3D.M4DirLevels
import SlabHeat3D.M4DirSumODE
import SlabHeat3D.M4DirInterval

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

/-- **One interval on the slab recursion** (pr:dir-energy): the pointwise energy inequality
`dir_energy_slab` on `(a,b)` except at one point, integrated by `dir_interval`, with the endpoint
comparisons `h1`, `h0` (from `end_lower_eta`, `end_upper_eta`):
`\sum_i(1+ξ)^{j_i}z_{1,i}\le(1-ξ)^4\sum_i(1+ξ)^{j_i}z_{0,i}+\int_a^b(c+(2m+3)η)+2\sum_iε_i`. -/
theorem dir_interval_slab (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (P m : ℕ)
    (Sw : ℕ → ℝ → Matrix J J ℝ) (S' : ℕ → ℝ → Matrix J J ℝ) (r1 : ℝ) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    {ra rb rc : ℝ} (hab : ra ≤ rb) (cS η : ℝ → ℝ) (hcS : Continuous cS) (hη : Continuous η)
    (hNc : ∀ i ∈ range (m+1),ContinuousOn (fun r => inner ℝ (prodOp (fun _ => Sw i (r1-r))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (Set.Icc ra rb))
    (hN0 : ∀ i ∈ range (m+1),∀ r ∈ Set.Ioo ra rb,r ≠ rc → 0 ≤ inner ℝ (prodOp (fun _ => Sw i (r1-r))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
    (hpt : ∀ r ∈ Set.Ioo ra rb,r ≠ rc →
      (∀ i,EDeriv (Sw i) (S' i r) (r1-r)) ∧ (∀ i,(Sw i (r1-r))ᵀ=Sw i (r1-r)) ∧
      (∀ i ≤ m,
        -∑ h,wLeg (Sw i (r1-r)) h (S' i r) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)+
          (2*inner ℝ (prodOp (fun _ => Sw i (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
              (slabA U sc i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+
            2*b0*inner ℝ (prodOp (fun _ => Sw i (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
              (slabPc U H a τ z i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)))+
          (ite (i < m) (2*inner ℝ (prodOp (fun _ => Sw (i+1) (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P (i+1) r))
            (slabRs U⁻¹ ε i (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))) 0) ≤
          -ξ*((2*i+4:ℕ)*inner ℝ (prodOp (fun _ => Sw i (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
            (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))+η r) ∧
      2*inner ℝ (prodOp (fun _ => Sw 0 (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P 0 r)) (χ r • S0) ≤ cS r+η r ∧
      ∀ i ≤ m,|2*b0*inner ℝ (prodOp (fun _ => Sw i (r1-r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))| ≤ η r)
    {z1 z0 e : ℕ → ℝ} (hz0 : ∀ i ∈ range (m+1),0 ≤ z0 i)
    (h1 : ∀ i ∈ range (m+1),(1+ξ)^(2*i+4)*z1 i-e i ≤ inner ℝ (prodOp (fun _ => Sw i (r1-rb))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i rb)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i rb))
    (h0 : ∀ i ∈ range (m+1),inner ℝ (prodOp (fun _ => Sw i (r1-ra))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i ra)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i ra) ≤
        (1-ξ)^(2*i+4)*z0 i+e i) :
    ∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*z1 i ≤ (1-ξ)^4*∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*z0 i+
      (∫ r in ra..rb,(cS r+(2*(m+1)+1)*η r))+2*∑ i ∈ range (m+1),e i := by
  set N := fun i r => inner ℝ (prodOp (fun _ => Sw i (r1-r))
      (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)) (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
  have hg : Continuous (fun r => cS r+(2*(m+1)+1)*η r) := hcS.add (continuous_const.mul hη)
  refine dir_interval (j:=fun i => 2*i+4) (range (m+1)) (fun i _ => by simp only; omega) hξ0 hξ1 hξ0 (N:=N)
    (H':=fun r => deriv (fun r => ∑ i ∈ range (m+1),N i r) r) hab hNc hN0 hg (c:=rc) ?_ hz0 h1 h0
  intro r hr hrc
  obtain ⟨hSd,hsym,hmain,hsrc,hlast⟩ := hpt r hr hrc
  obtain ⟨H',hH,hle⟩ := dir_energy_slab hν hε hs b0 H sc a τ z hχ S0 P m Sw (fun i => S' i r) r1 r hSd hsym
    (fun i => ((2*i+4:ℕ):ℝ)*N i r) hmain hsrc hlast
  have hD : deriv (fun r => ∑ i ∈ range (m+1),N i r) r=H' := hH.deriv
  refine ⟨by simp only [hD]; exact hH,?_⟩
  simp only [hD]
  have e1 : ξ*∑ i ∈ range (m+1),((2*i+4:ℕ):ℝ)*N i r=-(-ξ*∑ i ∈ range (m+1),((2*i+4:ℕ):ℝ)*N i r) := by ring
  rw [e1]; linarith

end
end SlabHeat3D
