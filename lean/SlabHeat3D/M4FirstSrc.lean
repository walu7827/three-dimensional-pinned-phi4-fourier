import SlabHeat3D.M4FirstLine
import SlabHeat3D.M4SrcWork

/-!
# M4: the first line of le:gr-identities on the trial's own source

The trial source is `S_0=nε𝖱G` with the slot rise `𝖱=riseL` (technical.tex,
`χnε𝖱_2O_2^{-1}F`). Flattened, the slot rise of a symmetric matrix is the energy tensor `𝖱_2`
(`toF_rise`): both are symmetric four-slot arrays with the same pairing against every symmetric
array (`raise_pair`). So `first_line0` applies to `Z_{0,0}` of the recursion itself, and for `l≥1`
the descent is bounded by `src_alloc_slab` and read through the true Gibbs pairing (`first_line_ins`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin MeasureTheory intervalIntegral Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

/-- Invariance under the adjacent swaps gives full slot symmetry. -/
theorem sym_of_adj {J' : Type*} {d : ℕ} (a : SlotArray J' (d+1))
    (h : ∀ i : Fin d,∀ t,a (slotPerm (Equiv.swap i.castSucc i.succ) t)=a t) : SlotSymmetric a := by
  intro p
  have hp : p ∈ Submonoid.closure (Set.range fun i : Fin d => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hp using Submonoid.closure_induction with
  | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact h i
  | one => intro t; rfl
  | mul x y _ _ hx hy =>
      intro t
      have e : slotPerm (x*y) t=slotPerm y (slotPerm x t) := by
        funext k; simp [slotPerm]
      rw [e,hy,hx]

/-- The flattened energy tensor `𝖱_2C` is slot symmetric. -/
theorem r2_sym (A : Matrix I I ℝ) (C : Matrix J J ℝ) :
    SlotSymmetric (fun t : Fin 4 → J => energyR2 A C (flat t)) := by
  refine sym_of_adj _ fun i t => ?_
  obtain ⟨h1,h2,h3⟩ := energy_R2_slot_symmetry A C (t 0) (t 1) (t 2) (t 3)
  fin_cases i <;> simp [slotPerm,flat,Equiv.swap_apply_def] <;> simp only [Fin.isValue] at h1 h2 h3 ⊢
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

/-- The flattened `𝖱_2C` as a tensor. -/
def r2T (A : Matrix I I ℝ) (C : Matrix J J ℝ) : Ten J 4 := WithLp.toLp 2 fun t => energyR2 A C (flat t)

/-- **The slot rise of a symmetric matrix is `𝖱_2`**: `riseL_A(C)=𝖱_2C` after flattening. -/
theorem rise_r2 (A : Matrix I I ℝ) {C : Matrix J J ℝ} (hC : ∀ a b,C a b=C b a) :
    riseL A 1 (WithLp.toLp 2 (matSlot C))=r2T A C := by
  set Δ := riseL A 1 (WithLp.toLp 2 (matSlot C))-r2T A C
  have hR : SlotSymmetric (riseL A 1 (WithLp.toLp 2 (matSlot C))).ofLp := slot_raise_symmetric A _
  have hΔ : SlotSymmetric Δ.ofLp := by
    intro p t
    simp only [Δ,WithLp.ofLp_sub,Pi.sub_apply,r2T]
    rw [hR p t]; congr 1; exact r2_sym A C p t
  have rp := raise_pair A hC hΔ
  have e1 : slotPair (slotRaise A (matSlot C)) Δ.ofLp=∑ t,(riseL A 1 (WithLp.toLp 2 (matSlot C))).ofLp t*Δ.ofLp t := rfl
  have e2 : (∑ s,energyR2 A C s*Δ.ofLp (flat.symm s))=∑ t,(r2T A C).ofLp t*Δ.ofLp t := by
    rw [← flat.symm.sum_comp]
    refine sum_congr rfl fun t _ => ?_
    simp [r2T]
  rw [e1,e2,← sub_eq_zero,← sum_sub_distrib] at rp
  have : ‖Δ‖^2=0 := by
    rw [← real_inner_self_eq_norm_sq]
    rw [← rp]
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    refine sum_congr rfl fun t _ => ?_
    simp only [Δ,WithLp.ofLp_sub,Pi.sub_apply]; ring
  have := pow_eq_zero_iff (n:=2) (by norm_num) |>.1 this
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem toF_r2T (A : Matrix I I ℝ) (C : Matrix J J ℝ) : toF (r2T A C)=energyR2 A C := by
  funext s; simp [toF_apply,r2T]

/-- The rise pairing is the descent pairing: `∑_t(𝖱X)_tb_t=-\tfrac1{12}⟨𝖣^↓b,X⟩`. -/
theorem raise_desc (A : Matrix I I ℝ) (X : Matrix J J ℝ) (b : Ten J 4) :
    (∑ t,slotRaise A (matSlot X) t*b.ofLp t)=-(1/12)*inner ℝ (descL A 1 b) (WithLp.toLp 2 (matSlot X)) := by
  have h := rise_work_fact A 1 (WithLp.toLp 2 (matSlot X)) b 1
  have e : inner ℝ b ((1:ℝ) • riseL A 1 (WithLp.toLp 2 (matSlot X)))=∑ t,slotRaise A (matSlot X) t*b.ofLp t := by
    rw [one_smul]
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    exact sum_congr rfl fun t _ => rfl
  rw [e] at h
  have f4 : ((1+3).factorial:ℝ)=24 := by norm_num [Nat.factorial]
  have f2 : ((1+1).factorial:ℝ)=2 := by norm_num [Nat.factorial]
  rw [f4,f2] at h
  linarith

section read
open scoped InnerProductSpace
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "v" => realTrial one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

/-- **A quadratic test grade reads the generator on a quartic grade through the descent**:
`n|⟨O_2X,LO_4b⟩|≤2‖X‖‖nε𝖣^↓b‖+24nε·ερ‖𝖱X‖‖b‖` (`E_4-1` by `near`). -/
theorem read_desc (hn : 0<n) {ρ : ℝ}
    {O₄ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₄ Q₄}
    (hD : DiagonalGradeEstimate U 1 1 ε ρ O₄ E₄ Q₄)
    {X : Matrix J J ℝ} (hX : ∀ a b,X a b=X b a) (b : Ten J 4) (hb : SlotSymmetric b.ofLp)
    {p : Phase n M → ℝ} (hp : Pol 4 p) (e : v hp.temperate=(O U b.ofLp).val) :
    (n:ℝ)*|⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate 1 1 ε 0 hp.temperate)⟫_ℝ| ≤
      2*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖*‖((n:ℝ)*ε) • descL U⁻¹ 1 b‖+
      (n:ℝ)*(ε*(24*(Real.sqrt (∑ t,slotRaise U⁻¹ (matSlot X) t^2)*(ε*ρ*cLength (symC _ hb).val)))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have inv : U⁻¹*U=1 := (physical_energy_root_inverse (n:=n) (M:=M) one_pos zero_le_one hε hs).1
  have d := descent0 one_pos zero_le_one hε hn inv hD hX hb hp e
  set G := ⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate 1 1 ε 0 hp.temperate)⟫_ℝ
  set Er := ε*(24*(Real.sqrt (∑ t,slotRaise U⁻¹ (matSlot X) t^2)*(ε*ρ*cLength (symC _ hb).val)))
  have rp := raise_pair U⁻¹ hX hb
  have ep : fourthTensorPair (energyR2 U⁻¹ X) (fun s => b.ofLp (flat.symm s))=
      24*slotPair (slotRaise U⁻¹ (matSlot X)) b.ofLp := by
    rw [rp]; simp only [fourthTensorPair]; norm_num [Nat.factorial]
  have rd := raise_desc U⁻¹ X b
  have e2 : ε*fourthTensorPair (energyR2 U⁻¹ X) (fun s => b.ofLp (flat.symm s))=
      -(2/n)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 b) (WithLp.toLp 2 (matSlot X)) := by
    rw [ep]; unfold slotPair; rw [rd,inner_smul_left]; simp only [RCLike.conj_to_real]; field_simp; ring
  rw [e2] at d
  have cs := abs_real_inner_le_norm (((n:ℝ)*ε) • descL U⁻¹ 1 b) (WithLp.toLp 2 (matSlot X) : Ten J 2)
  have : |G| ≤ Er+2/n*(‖((n:ℝ)*ε) • descL U⁻¹ 1 b‖*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖) := by
    have h1 : |G| ≤ |G+-(2/n)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 b) (WithLp.toLp 2 (matSlot X))|+
        |(2/n)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 b) (WithLp.toLp 2 (matSlot X))| := by
      have := abs_add_le (G+-(2/n)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 b) (WithLp.toLp 2 (matSlot X)))
        ((2/n)*inner ℝ (((n:ℝ)*ε) • descL U⁻¹ 1 b) (WithLp.toLp 2 (matSlot X)))
      simpa using this
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2/n)] at h1
    have h2 := mul_le_mul_of_nonneg_left cs (by positivity : (0:ℝ) ≤ 2/n)
    linarith
  have := mul_le_mul_of_nonneg_left this hn'.le
  calc (n:ℝ)*|G| ≤ (n:ℝ)*(Er+2/n*(‖((n:ℝ)*ε) • descL U⁻¹ 1 b‖*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖)) := this
    _ = _ := by field_simp; ring

end read

/-! ### Along the recursion -/

section rec
open scoped InnerProductSpace
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M one_pos zero_le_one hε hs)
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "v" => realTrial one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

/-- The first level of the recursion is the allocation of all its insertions. -/
theorem rec0_alloc (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten J 4) (l : ℕ) (r : ℝ) :
    recSlab U U⁻¹ ε b0 H sc a τ z χ S0 0 l r=alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-sc 0 • 1)
      (grP U H a τ z (1+3)) b0 l (fun u => χ u • S0) r := by
  have hcomm : Commute ((n:ℝ) • cSum (j:=2*0+4) (D)ᵀ-sc 0 • 1) (grP U H a τ z (2*0+4)) := by
    have h1 := (grP_comm (n:=n) (M:=M) one_pos hε hs H a τ z (2*0+4)).symm
    refine ContinuousLinearMap.ext fun w => ?_
    have := congrArg (fun T => T w) h1.eq
    simp only [ContinuousLinearMap.mul_apply] at this ⊢
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      map_sub,map_smul,this]
  unfold recSlab
  exact recZ0_alloc _ _ _ b0 (hχ.smul continuous_const) hcomm l r

/-- **le:gr-identities, first line, `l=0`, on the trial's own tensor**: with `S_0=nε𝖱G`, `G=C`
symmetric, `|n⟨O_2X,LO_4Z_{0,0}(r)⟩+b_0χ(r)⟨X,D_nC⟩|` is at most `n` times the errors of
`first_line0` (`c=nε`). -/
theorem first_line_rec (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) (hb0 : b0=n*ε^2) {χ χ' : ℝ → ℝ} (hχ : ∀ x,HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    {L0 L1 K B r ρ : ℝ} (hL0 : ∀ x,|χ x| ≤ L0) (hL1 : ∀ x,|χ' x| ≤ L1) (hsd : 0 ≤ sc 0) (hK : 0 ≤ K)
    (hB : 1 ≤ B) (hr : 0 ≤ r) (hrB : r ≤ B)
    {O₄ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₄ Q₄}
    (hD : DiagonalGradeEstimate U 1 1 ε ρ O₄ E₄ Q₄)
    (X C : Matrix J J ℝ) (hX : ∀ a b,X a b=X b a) (hC : ∀ a b,C a b=C b a)
    (tail : ∀ a b,0 ≤ a → a ≤ b → b ≤ B*n → |∫ t in a..b,dnP hε hs X C t| ≤ K*(1+a)^(-((1:ℝ)/6)))
    (hb : SlotSymmetric (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) (WithLp.toLp 2 (matSlot C))) 0 0 r).ofLp)
    {p : Phase n M → ℝ} (hp : Pol 4 p)
    (e : v hp.temperate=(O U (recSlab U U⁻¹ ε b0 H sc a τ z χ
      ((((n:ℝ)*ε) • riseL U⁻¹ 1) (WithLp.toLp 2 (matSlot C))) 0 0 r).ofLp).val) :
    |(n:ℝ)*⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate 1 1 ε 0 hp.temperate)⟫_ℝ+
        b0*χ r*quadraticTensorPair X (physicalFourthReturn one_pos zero_le_one hε hs C)| ≤
      (n:ℝ)*(ε*|(n:ℝ)*ε| *((6/5*((L1+sc 0*L0)/n*K)*(1+n*r)^((5:ℝ)/6)+L0*K*(1+n*min r 1)^(-((1:ℝ)/6)))/n)+
      ε*(24*(Real.sqrt (∑ t,slotRaise U⁻¹ (matSlot X) t^2)*(ε*ρ*cLength (symC _ hb).val)))) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun x => (hχ x).continuousAt
  have eq : recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) (WithLp.toLp 2 (matSlot C))) 0 0 r=
      duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sc 0 • 1) (fun u => χ u • (((n:ℝ)*ε) • r2T U⁻¹ C)) r := by
    rw [rec0_alloc hε hs b0 H sc a τ z hχc,alloc_zero _ (hχc.smul continuous_const)]
    rw [ContinuousLinearMap.smul_apply,rise_r2 U⁻¹ hC]
  have hb' : SlotSymmetric (duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sc 0 • 1) (fun u => χ u • (((n:ℝ)*ε) • r2T U⁻¹ C)) r).ofLp := by
    rw [← eq]; exact hb
  have e' : v hp.temperate=(O U (duh ((n:ℝ) • cSum (j:=4) (D)ᵀ-sc 0 • 1)
      (fun u => χ u • (((n:ℝ)*ε) • r2T U⁻¹ C)) r).ofLp).val := by rw [← eq]; exact e
  have f := first_line0 hε hs hn hχ hχ' hL0 hL1 hsd hK hB hr hrB hD X C hX (r2T U⁻¹ C) (toF_r2T U⁻¹ C)
    tail hb' hp e'
  have hsymC : cLength (symC _ hb').val=cLength (symC _ hb).val := by
    simp only [symC]; rw [eq]
  rw [hsymC] at f
  have key : (n:ℝ)*⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate 1 1 ε 0 hp.temperate)⟫_ℝ+
        b0*χ r*quadraticTensorPair X (physicalFourthReturn one_pos zero_le_one hε hs C)=
      (n:ℝ)*(⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate 1 1 ε 0 hp.temperate)⟫_ℝ+
        ε*((n:ℝ)*ε)*(χ r/n*quadraticTensorPair X (physicalFourthReturn one_pos zero_le_one hε hs C))) := by
    rw [hb0]; field_simp
  rw [key,abs_mul,abs_of_pos hn']
  exact mul_le_mul_of_nonneg_left f hn'.le

/-- **le:gr-identities, first line, `m` insertions**: `n|⟨O_2X,LO_4\,alloc_m(χS_0)(r)⟩|` is at most
`2‖X‖|b_0|` times the bound of `src_alloc_slab`, plus the `E_4-1` term. With `m≥1` the weight is
`≤e^{b_0r}C_χ(b_0/n)t`, so this is `O(n^{-1/13})` times coarse factors. -/
theorem first_line_ins (hn : 0<n) (dd : J) {ι : Type*} [Fintype ι]
    {H τmax : ℝ} (hH : 0 ≤ H) (hτmax : 0 ≤ τmax) (a τ : ι → ℝ) (hτ : ∀ ν',0 ≤ H+τ ν') (hτ' : ∀ ν',τ ν' ≤ τmax)
    (z : ι → ℤ × ℤ) (m : ℕ) {b0 s C r κ0 κ1 Tst ρ : ℝ} (hb0 : b0=n*ε^2) (hc : 0<C) (hr : 0 ≤ r)
    (hκ0 : 0 ≤ κ0) (hκ : 0 ≤ κ1) (hTst : n*r+(0+(m:ℝ)*(H+τmax)) ≤ Tst)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (χ : ℝ → ℝ) (hχ : Continuous χ) (G : Matrix J J ℝ) (hG : SlotSymmetric (matSlot G))
    (hw : ∀ t ∈ Set.Icc 0 (n*r),|(b0*(t/n))^m/(m.factorial:ℝ)*Real.exp (-(s*(t/n)))*χ (r-t/n)| ≤ κ0+κ1*t)
    {O₄ : symmetricTensors J (2*(0+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₄ Q₄}
    (hD : DiagonalGradeEstimate U 1 1 ε ρ O₄ E₄ Q₄)
    {X : Matrix J J ℝ} (hX : ∀ a b,X a b=X b a)
    (hb : SlotSymmetric (alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-s • 1) (grP U H a τ z (1+3)) b0 m
        (fun u => χ u • (((n:ℝ)*ε) • riseL U⁻¹ 1) (WithLp.toLp 2 (matSlot G))) r).ofLp)
    {p : Phase n M → ℝ} (hp : Pol 4 p)
    (e : v hp.temperate=(O U (alloc ((n:ℝ) • cSum (j:=1+3) (D)ᵀ-s • 1) (grP U H a τ z (1+3)) b0 m
        (fun u => χ u • (((n:ℝ)*ε) • riseL U⁻¹ 1) (WithLp.toLp 2 (matSlot G))) r).ofLp).val) :
    (n:ℝ)*|⟪(O U (matSlot X)).val,v (physical_trial_generator_temperate 1 1 ε 0 hp.temperate)⟫_ℝ| ≤
      2*‖(WithLp.toLp 2 (matSlot X) : Ten J 2)‖*(abs b0*(((((1+3).factorial:ℝ)/((1+1).factorial:ℝ))*(((1:ℕ):ℝ)+1)^2)*
      (√(physRowConst 1)*((((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^m*
        ((√(physRowConst 1^3)*EulerSum.mixedCost44 1 C*‖(WithLp.toLp 2 (matSlot G) : Ten J 2)‖)*
          (13*κ0+κ1*(13/12*(1+n*r)^((12:ℝ)/13))))))))+
      (n:ℝ)*(ε*(24*(Real.sqrt (∑ t,slotRaise U⁻¹ (matSlot X) t^2)*(ε*ρ*cLength (symC _ hb).val)))) := by
  have rd := read_desc hε hs hn hD hX _ hb hp e
  have sa := src_alloc_slab one_pos hε hs hn dd hH hτmax a τ hτ hτ' z m hb0 hc hr hκ0 hκ hTst decay χ hχ
    (WithLp.toLp 2 (matSlot G)) hG hw (s:=s)
  refine rd.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left sa (by positivity)

end rec

end
end SlabHeat3D
