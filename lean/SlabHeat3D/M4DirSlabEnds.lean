import SlabHeat3D.M4DirSlabEnd
import SlabHeat3D.M4DirLevelFirst
import SlabHeat3D.M4DirTransTen

/-!
# M4, pr:dir-energy: both endpoints of the slab weight with one rate

`slab_end_lower` and `slab_end_upper` with the constants chosen once (directional.tex pr:dir-energy,
"Compare the endpoints leg by leg"). With the strict symbol `b(0)≥κ`, `b(T_0)≤-κ` (`0<κ≤1`, `0<τ≤1`),
`ζ=κτ/4`, `δ=κ/(12(K_0+K_0'+1))`, `1/n,ε≤δ`, and the boundary term `E=δ_b(B^h)^TB^h` of eq:dir-S paid by
`δ_bc_D^{2h}≤κ/432` (the bound exported by `level_slab`), the weight `S_s` of `level_slab` satisfies
`N^{S_s(0)}≥(1+κτ/4)^j‖Z‖^2-err` and `N^{S_s(T_0)}≤(1-κτ/4)^j‖Z‖^2+err`, with
`err=j3^j(c_1+|τC_n|K_H\sum_{l<L}c_D^{2l})(‖Z‖‖𝖢_jZ‖+‖𝖢_jZ‖^2)`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem bil_psd_nonneg {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ} (hA : A.PosSemidef) (y : X → ℝ) :
    0 ≤ bil A y y := by
  have h := (posSemidef_iff_dotProduct_mulVec.mp hA).2 y
  rw [bil_dot]; simpa using h

set_option maxHeartbeats 1000000 in
/-- **Both endpoints of the slab weight with one rate `κτ/4`.** -/
theorem slab_ends {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) {ι : Type} (S : Finset ι)
    {TE TO : ι → C(SlabWave,ℝ)} (hT : ∀ i,(∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) (hT0 : 0 ≤ T0) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    (A : ℝ) (R0 : ℕ) {τ κ δb : ℝ} (hτ : 0<τ) (hτ1 : τ ≤ 1) (hκ : 0<κ) (hκ1 : κ ≤ 1)
    (hb0 : ∀ x,0 ≤ x → x ≤ 1 → ∀ k,κ ≤ b 0 x k) (hbT : ∀ x,0 ≤ x → x ≤ 1 → ∀ k,b T0 x k ≤ -κ)
    (hδb : 0<δb) (hδbc : δb*driftCost ν 1^(2*(2*R0+4)) ≤ κ/432) :
    ∃ c1 η₀ e1 : ℝ,0 ≤ c1 ∧ 0<η₀ ∧ 0<e1 ∧ ∃ N : ℕ,
    ∀ n ≥ N,∀ (M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → ε ≤ e1 → 2*(R0+1)<n+1 →
    ∀ c0 : ℝ,(∀ i,|3*ε*(hartreeProfile n M p zero_le_one hε hs i-c0)| ≤ η₀) →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
    ∀ (Cn : ℝ) (Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {KH : ℝ} {L : ℕ},0 ≤ KH →
    (∀ y,|bil Hb y y| ≤ KH*∑ l ∈ range L,faceMom (hartreeEnergyRoot n M p zero_le_one hε hs) y l^2) →
    let B := (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ
    let Ss := fun t => (1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO t-Cn • Hb+
        δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))))+
      (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))))ᵀ)
    (Ss 0).PosSemidef → ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-Ss 0).PosSemidef →
    (Ss T0).PosSemidef → ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-Ss T0).PosSemidef →
    ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
    (1+κ*τ/4)^j*‖Z‖^2-j*3^j*((c1+|τ*Cn| *KH*∑ l ∈ range L,driftCost ν 1^(2*l))*
        (‖Z‖*‖cSum B Z‖+‖cSum B Z‖^2)) ≤ inner ℝ (prodOp (fun _ => Ss 0) Z) Z ∧
    inner ℝ (prodOp (fun _ => Ss T0) Z) Z ≤ (1-κ*τ/4)^j*‖Z‖^2+j*3^j*((c1+|τ*Cn| *KH*∑ l ∈ range L,driftCost ν 1^(2*l))*
        (‖Z‖*‖cSum B Z‖+‖cSum B Z‖^2)) := by
  have hζ : 0<κ*τ/4 := by positivity
  obtain ⟨σ,K0,Kf,Cf,η₀,hσ,hK0,hKf,hCf,hη₀,R,N,C,hC,hL⟩ :=
    slab_end_lower p he0 he00 S hT T0 hT0 hc hbe A R0 hτ.le hb0 hζ
  obtain ⟨σ',K0',Kf',Cf',η₀',hσ',hK0',hKf',hCf',hη₀',R',N',C',hC',hU⟩ :=
    slab_end_upper p he0 he00 S hT T0 hT0 hc hbe A R0 hτ.le hbT hζ
  set δ := κ/(12*(K0+K0'+1)) with hδdef
  have hδ : 0<δ := by positivity
  set c1 := (C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+(C'*Real.exp (σ'*R')+τ*(Kf'*(1+1/δ)))*Cf' with hc1
  have hcl : 0 ≤ (C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf := by positivity
  have hcu : 0 ≤ (C'*Real.exp (σ'*R')+τ*(Kf'*(1+1/δ)))*Cf' := by positivity
  refine ⟨c1,min η₀ η₀',δ,by positivity,lt_min hη₀ hη₀',hδ,max (max N N') (⌈1/δ⌉₊+2),?_⟩
  intro n hn M _ ε hε hs heε heδ hR c0 hprof fE fO hf hfE hfO Cn Hb KH L hKH hH B Ss hS0 hSc0 hST hScT j Z
  have hnN : n ≥ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN' : n ≥ N' := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnc : ⌈1/δ⌉₊+2 ≤ n := le_trans (le_max_right _ _) hn
  have h2 : 2 ≤ n := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hnd : 1/(n:ℝ) ≤ δ := by
    have h1 : 1/δ ≤ (n:ℝ) := by
      have := Nat.le_ceil (1/δ)
      have : ((⌈1/δ⌉₊+2 : ℕ):ℝ) ≤ n := by exact_mod_cast hnc
      push_cast at this; linarith
    rw [div_le_iff₀ hn0]; rw [div_le_iff₀ hδ] at h1; linarith
  have hKδ : K0*(1/n+ε+δ) ≤ κ/4 ∧ K0'*(1/n+ε+δ) ≤ κ/4 := by
    have h3 : 1/(n:ℝ)+ε+δ ≤ 3*δ := by linarith
    have h0 : 0 ≤ 1/(n:ℝ)+ε+δ := by positivity
    have e : 3*δ*(K0+K0'+1)=κ/4 := by rw [hδdef]; field_simp; ring
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h3 hK0, mul_nonneg hK0' h0]
    · nlinarith [mul_le_mul_of_nonneg_left h3 hK0', mul_nonneg hK0 h0]
  have hβ0 : 0 ≤ driftCost ν 1 := zero_le_one.trans (drift_cost_one zero_le_one)
  have hβ : ‖(energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ‖ ≤ driftCost ν 1 := by
    rw [transpose_norm192]
    exact op192 hβ0 (energy_drift_bound p zero_le_one hε hs)
  have hEpsd : (δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self (B^(2*R0+4))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.smul hδb.le
  have hE0 : ∀ y,0 ≤ bil (δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))) y y := fun y => bil_psd_nonneg hEpsd y
  set eE := δb*driftCost ν 1^(2*(2*R0+4)) with heE
  have hEe : ∀ y,bil (δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))) y y ≤
      eE*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y := by
    intro y
    have h := le_abs_self _ |>.trans (hb_bil p hε hs δb (2*R0+4) y y)
    rw [bil_one_eq y,abs_of_pos hδb] at *
    linarith only [h]
  have hprofL : ∀ i,|3*ε*(hartreeProfile n M p zero_le_one hε hs i-c0)| ≤ η₀ := fun i => (hprof i).trans (min_le_left _ _)
  have hprofU : ∀ i,|3*ε*(hartreeProfile n M p zero_le_one hε hs i-c0)| ≤ η₀' := fun i => (hprof i).trans (min_le_right _ _)
  have hκτ : κ*τ ≤ 1 := by nlinarith only [hκ,hτ,hκ1,hτ1]
  set W := ‖Z‖*‖cSum B Z‖+‖cSum B Z‖^2 with hW
  have hW0 : 0 ≤ W := by positivity
  set Sβ := ∑ l ∈ range L,driftCost ν 1^(2*l) with hSb
  have hS0b : 0 ≤ Sβ := sum_nonneg fun _ _ => pow_nonneg hβ0 _
  have hj32 : (3/2:ℝ)^(j-1) ≤ (3/2)^j := pow_le_pow_right₀ (by norm_num) (Nat.sub_le j 1)
  constructor
  · set q := 1+κ*τ-κ*τ/4-τ*(K0*(1/n+ε+δ)) with hq
    have hτK : τ*(K0*(1/n+ε+δ)) ≤ τ*(κ/4) := mul_le_mul_of_nonneg_left hKδ.1 hτ.le
    have hτK0 : 0 ≤ τ*(K0*(1/n+ε+δ)) := by positivity
    have hqa : 1+κ*τ/4 ≤ q := by rw [hq]; linarith only [hτK,hζ]
    have hqb : q ≤ 2 := by rw [hq]; linarith only [hτK0,hκτ]
    have hq1 : 1 ≤ q := by linarith only [hqa,hζ]
    have h := hL hδ n hnN M ε hε hs heε hR h2 c0 hprofL hf hfE hfO Cn Hb (δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4)))
      hE0 hKH hH hβ0 hβ hS0 hSc0 hq1 Z
    have hp1 : (1+κ*τ/4)^j ≤ q^j := pow_le_pow_left₀ (by positivity) hqa j
    have hp2 : q^j ≤ 2^j := pow_le_pow_left₀ (by linarith) hqb j
    have hp3 : q^j*(3/2:ℝ)^(j-1) ≤ 3^j := by
      have : (2:ℝ)^j*(3/2)^j=3^j := by rw [← mul_pow]; norm_num
      calc q^j*(3/2:ℝ)^(j-1) ≤ 2^j*(3/2)^j := mul_le_mul hp2 hj32 (by positivity) (by positivity)
        _ = 3^j := this
    have hX : (C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+|τ*Cn| *KH*Sβ ≤ c1+|τ*Cn| *KH*Sβ := by rw [hc1]; linarith only [hcu]
    have hm1 := mul_le_mul_of_nonneg_right hp1 (sq_nonneg ‖Z‖)
    have hm2 : (j:ℝ)*q^j*((3/2:ℝ)^(j-1)*(((C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+(|τ*Cn| *KH)*Sβ)*W)) ≤
        j*3^j*((c1+|τ*Cn| *KH*Sβ)*W) := by
      have e : (j:ℝ)*q^j*((3/2:ℝ)^(j-1)*(((C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+(|τ*Cn| *KH)*Sβ)*W))=
          j*(q^j*(3/2:ℝ)^(j-1))*(((C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+(|τ*Cn| *KH)*Sβ)*W) := by ring
      rw [e]
      have hA0 : 0 ≤ ((C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+(|τ*Cn| *KH)*Sβ)*W :=
        mul_nonneg (add_nonneg hcl (mul_nonneg (mul_nonneg (abs_nonneg _) hKH) hS0b)) hW0
      have hX' := mul_le_mul_of_nonneg_right hX hW0
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have := mul_le_mul hp3 hX' hA0 (by positivity)
      have := mul_le_mul_of_nonneg_left this hj0
      linarith only [this]
    have h' : q^j*‖Z‖^2-j*q^j*((3/2:ℝ)^(j-1)*(((C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+(|τ*Cn| *KH)*Sβ)*W)) ≤
        inner ℝ (prodOp (fun _ => Ss 0) Z) Z := h
    exact le_trans (sub_le_sub hm1 hm2) h'
  · obtain ⟨q,hq⟩ : ∃ q : ℝ,q=1-κ*τ+κ*τ/4+τ*(K0'*(1/n+ε+δ))+τ*eE := ⟨_,rfl⟩
    have hτK : τ*(K0'*(1/n+ε+δ)) ≤ τ*(κ/4) := mul_le_mul_of_nonneg_left hKδ.2 hτ.le
    have hτE : τ*eE ≤ τ*(κ/432) := mul_le_mul_of_nonneg_left hδbc hτ.le
    have hnεδ : 0 ≤ 1/(n:ℝ)+ε+δ := add_nonneg (add_nonneg (one_div_nonneg.mpr hn0.le) hε) hδ.le
    have hτK0 : 0 ≤ τ*(K0'*(1/n+ε+δ)) := mul_nonneg hτ.le (mul_nonneg hK0' hnεδ)
    have hτE0 : 0 ≤ τ*eE := mul_nonneg hτ.le (mul_nonneg hδb.le (pow_nonneg hβ0 _))
    have hκτ0 : 0 ≤ κ*τ := mul_nonneg hκ.le hτ.le
    have hqa : q ≤ 1-κ*τ/4 := by rw [hq]; linarith only [hτK,hτE,hκτ0]
    have hq0 : 0 ≤ q := by rw [hq]; linarith only [hτK0,hτE0,hκτ]
    have hq1 : q ≤ 1 := by linarith only [hqa,hκτ0]
    have h := hU hδ n hnN' M ε hε hs heε hR h2 c0 hprofU hf hfE hfO Cn Hb (δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4))) hEe hKH hH hβ0 hβ hST hScT (hq ▸ hq0) (hq ▸ hq1) Z
    rw [← hq] at h
    have hp1 : q^j ≤ (1-κ*τ/4)^j := pow_le_pow_left₀ hq0 hqa j
    have hm1 := mul_le_mul_of_nonneg_right hp1 (sq_nonneg ‖Z‖)
    have hp3 : (3/2:ℝ)^(j-1) ≤ 3^j := hj32.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
    have hm2 : (j:ℝ)*((3/2:ℝ)^(j-1)*(((C'*Real.exp (σ'*R')+τ*(Kf'*(1+1/δ)))*Cf'+(|-(τ*Cn)| *KH)*Sβ)*W)) ≤
        j*3^j*((c1+|τ*Cn| *KH*Sβ)*W) := by
      rw [abs_neg]
      have hA0 : 0 ≤ ((C'*Real.exp (σ'*R')+τ*(Kf'*(1+1/δ)))*Cf'+(|τ*Cn| *KH)*Sβ)*W :=
        mul_nonneg (add_nonneg hcu (mul_nonneg (mul_nonneg (abs_nonneg _) hKH) hS0b)) hW0
      have hX : ((C'*Real.exp (σ'*R')+τ*(Kf'*(1+1/δ)))*Cf'+(|τ*Cn| *KH)*Sβ)*W ≤ (c1+|τ*Cn| *KH*Sβ)*W :=
        mul_le_mul_of_nonneg_right (by rw [hc1]; linarith only [hcl]) hW0
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have := mul_le_mul hp3 hX hA0 (by positivity)
      have := mul_le_mul_of_nonneg_left this hj0
      linarith only [this]
    have h' : inner ℝ (prodOp (fun _ => Ss T0) Z) Z ≤ q^j*‖Z‖^2+j*((3/2:ℝ)^(j-1)*
        (((C'*Real.exp (σ'*R')+τ*(Kf'*(1+1/δ)))*Cf'+(|-(τ*Cn)| *KH)*Sβ)*W)) := h
    exact le_trans h' (add_le_add hm1 hm2)

end
end SlabHeat3D
