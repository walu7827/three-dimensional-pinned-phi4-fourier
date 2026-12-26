import SlabHeat3D.M4TwoInd
import SlabHeat3D.M4RecExp

/-!
# M4: the two-leg constants `twoA` are coarse

growing.tex, proof of le:gr-identities, fourth line: the two-leg readings of `Z_{i,l}` cost
`twoA_{i,l}`. `twoA` follows the recursion with rise cost `ε(2i+4)(KnB)^{1/2}`, insertion
cost `|b_0|B(2i+4)S_a`, and source `13ε(2i+4)c_1X_{i,l}`. If the costs are `≤G` (`G≥1`) and
the sources `≤S` for `i≤m`, `l≤L`, then `twoA_{i,l}≤(3G)^{i+l}(A_{00}+S)` (`twoA_le`); at the
paper's scales this is `e^{E(1+k^{11}u_*^3)}(A_{00}+S)` (`pow3_exp_le`).
-/

namespace SlabHeat3D
noncomputable section

/-- **`twoA_{i,l}≤(3G_r)^i(3G_q)^l(A_{00}+S)`**: rise costs `\le G_r`, insertion costs `\le G_q`. -/
theorem twoA_le {A00 ε b0 B Sa nB K c1 Gr Gq S : ℝ} {X : ℕ → ℕ → ℝ} (m L : ℕ) (hA : 0 ≤ A00)
    (hε : 0 ≤ ε) (hB : 0 ≤ B) (hSa : 0 ≤ Sa) (hc1 : 0 ≤ c1) (hX0 : ∀ i l,0 ≤ X i l)
    (hGr : 1 ≤ Gr) (hGq : 1 ≤ Gq) (hS : 0 ≤ S)
    (hk : ∀ i' < m,ε*((((2*i'+3:ℕ):ℝ)+1)*Real.sqrt (K*nB)) ≤ Gr)
    (hq : ∀ i' ≤ m,|b0| *(B*(((2*i'+4:ℕ):ℝ)*Sa)) ≤ Gq)
    (hs : ∀ i' l',i' < m → l' ≤ L → ε*((((2*i'+3:ℕ):ℝ)+1)*(c1*X i' l'*13)) ≤ S) :
    ∀ i l,i ≤ m → l ≤ L → twoA A00 ε b0 B Sa nB K c1 X i l ≤ (3*Gr)^i*(3*Gq)^l*(A00+S)
  | 0,0,_,_ => by simp only [twoA]; norm_num; linarith
  | 0,l+1,hi,hl => by
      simp only [twoA]
      have ih := twoA_le m L hA hε hB hSa hc1 hX0 hGr hGq hS hk hq hs 0 l hi (by omega)
      have t0 := twoA_nonneg b0 nB K hA hε hB hSa hc1 hX0 0 l
      have q0 := hq 0 (by omega)
      have e : |b0| *(B*((4:ℝ)*Sa*twoA A00 ε b0 B Sa nB K c1 X 0 l)) =
          (|b0| *(B*(((2*0+4:ℕ):ℝ)*Sa)))*twoA A00 ε b0 B Sa nB K c1 X 0 l := by push_cast; ring
      rw [e]
      have P0 : 0 ≤ (3*Gr)^0*(3*Gq)^l*(A00+S) := by
        have : (0:ℝ) ≤ 3*Gq := by linarith
        positivity
      calc _ ≤ Gq*((3*Gr)^0*(3*Gq)^l*(A00+S)) := mul_le_mul q0 ih t0 (by linarith)
        _ ≤ (3*Gr)^0*(3*Gq)^(l+1)*(A00+S) := by
          have e2 : (3*Gr)^0*(3*Gq)^(l+1)*(A00+S) = 3*(Gq*((3*Gr)^0*(3*Gq)^l*(A00+S))) := by ring
          rw [e2]; nlinarith
  | i+1,0,hi,hl => by
      simp only [twoA]
      have ih := twoA_le m L hA hε hB hSa hc1 hX0 hGr hGq hS hk hq hs i 0 (by omega) hl
      have t0 := twoA_nonneg b0 nB K hA hε hB hSa hc1 hX0 i 0
      have k0 := hk i (by omega)
      have s0 := hs i 0 (by omega) hl
      have G0 : (0:ℝ) ≤ 3*Gr := by linarith
      have e : ε*((((2*i+3:ℕ):ℝ)+1)*(c1*X i 0*13+Real.sqrt (K*nB)*twoA A00 ε b0 B Sa nB K c1 X i 0)) =
          ε*((((2*i+3:ℕ):ℝ)+1)*(c1*X i 0*13))+
            (ε*((((2*i+3:ℕ):ℝ)+1)*Real.sqrt (K*nB)))*twoA A00 ε b0 B Sa nB K c1 X i 0 := by ring
      rw [e]
      have m1 := mul_le_mul k0 ih t0 (by linarith)
      have e2 : (3*Gr)^(i+1)*(3*Gq)^0*(A00+S) = 3*(Gr*((3*Gr)^i*(3*Gq)^0*(A00+S))) := by ring
      rw [e2]
      have P0 : 0 ≤ (3*Gr)^i*(3*Gq)^0*(A00+S) := by positivity
      have P1 : A00+S ≤ (3*Gr)^i*(3*Gq)^0*(A00+S) := by
        have : (1:ℝ) ≤ (3*Gr)^i := one_le_pow₀ (by linarith)
        simp only [pow_zero,mul_one]; nlinarith
      have : A00+S ≤ Gr*((3*Gr)^i*(3*Gq)^0*(A00+S)) := by nlinarith
      linarith
  | i+1,l+1,hi,hl => by
      simp only [twoA]
      have ih1 := twoA_le m L hA hε hB hSa hc1 hX0 hGr hGq hS hk hq hs i (l+1) (by omega) hl
      have ih2 := twoA_le m L hA hε hB hSa hc1 hX0 hGr hGq hS hk hq hs (i+1) l hi (by omega)
      have t1 := twoA_nonneg b0 nB K hA hε hB hSa hc1 hX0 i (l+1)
      have t2 := twoA_nonneg b0 nB K hA hε hB hSa hc1 hX0 (i+1) l
      have k0 := hk i (by omega)
      have q0 := hq (i+1) hi
      have s0 := hs i (l+1) (by omega) hl
      have G0 : (0:ℝ) ≤ 3*Gr := by linarith
      have G1 : (0:ℝ) ≤ 3*Gq := by linarith
      set Pw := (3*Gr)^(i+1)*(3*Gq)^(l+1)*(A00+S)
      have Pw0 : 0 ≤ Pw := by positivity
      have P1 : A00+S ≤ Pw := by
        have : (1:ℝ) ≤ (3*Gr)^(i+1) := one_le_pow₀ (by linarith)
        have : (1:ℝ) ≤ (3*Gq)^(l+1) := one_le_pow₀ (by linarith)
        have : (1:ℝ) ≤ (3*Gr)^(i+1)*(3*Gq)^(l+1) := by nlinarith
        nlinarith
      have e : ε*((((2*i+3:ℕ):ℝ)+1)*(c1*X i (l+1)*13+Real.sqrt (K*nB)*twoA A00 ε b0 B Sa nB K c1 X i (l+1)))+
          |b0| *(B*(((2*(i+1)+4:ℕ):ℝ)*Sa*twoA A00 ε b0 B Sa nB K c1 X (i+1) l)) =
          ε*((((2*i+3:ℕ):ℝ)+1)*(c1*X i (l+1)*13))+
            (ε*((((2*i+3:ℕ):ℝ)+1)*Real.sqrt (K*nB)))*twoA A00 ε b0 B Sa nB K c1 X i (l+1)+
            (|b0| *(B*(((2*(i+1)+4:ℕ):ℝ)*Sa)))*twoA A00 ε b0 B Sa nB K c1 X (i+1) l := by ring
      rw [e]
      have m1 := mul_le_mul k0 ih1 t1 (by linarith)
      have m2 := mul_le_mul q0 ih2 t2 (by linarith)
      have r1 : Gr*((3*Gr)^i*(3*Gq)^(l+1)*(A00+S)) = Pw/3 := by simp only [Pw]; ring
      have r2 : Gq*((3*Gr)^(i+1)*(3*Gq)^l*(A00+S)) = Pw/3 := by simp only [Pw]; ring
      rw [r1] at m1; rw [r2] at m2
      have : S ≤ Pw/3 := by
        have hQ : (1:ℝ) ≤ (3*Gr)^i*(3*Gq)^(l+1) := by
          have h1 : (1:ℝ) ≤ (3*Gr)^i := one_le_pow₀ (by linarith)
          have h2 : (1:ℝ) ≤ (3*Gq)^(l+1) := one_le_pow₀ (by linarith)
          calc (1:ℝ) = 1*1 := by ring
            _ ≤ _ := mul_le_mul h1 h2 zero_le_one (by linarith)
        have e3 : Pw/3 = Gr*(((3*Gr)^i*(3*Gq)^(l+1))*(A00+S)) := by simp only [Pw]; ring
        have hAS : 0 ≤ A00+S := by linarith
        rw [e3]
        calc S ≤ A00+S := by linarith
          _ = 1*(1*(A00+S)) := by ring
          _ ≤ Gr*(((3*Gr)^i*(3*Gq)^(l+1))*(A00+S)) :=
            mul_le_mul hGr (mul_le_mul_of_nonneg_right hQ hAS) (by positivity) (by linarith)
      linarith

/-- **`(3G)^N` at the paper's scales**: `N≤(C_2+1)(1+k+k^8u_*^2)`, `G≤e^{C_1(1+k^2u_*)}`. -/
theorem pow3_exp_le (n N : ℕ) {G C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hG0 : 0 ≤ G)
    (hG : G ≤ Real.exp (C1*(1+(cutDegree n:ℝ)^2*cutU n)))
    (hN : (N:ℝ) ≤ (C2+1)*(1+(cutDegree n:ℝ)+(cutDegree n:ℝ)^8*cutU n^2)) :
    (3*G)^N ≤ Real.exp ((48*((C2+1)*(2+C1)))*(1+(cutDegree n:ℝ)^11*cutU n^3)) := by
  set kk := (cutDegree n:ℝ)
  set u := cutU n
  have k0 : 0 ≤ kk := Nat.cast_nonneg _
  have u0 : 0 ≤ u := cutU_nonneg _
  have h3 : 3*G ≤ Real.exp (2+C1*(1+kk^2*u)) := by
    rw [Real.exp_add]
    have : (3:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1:ℝ)
      have h2 : Real.exp 2 = Real.exp 1^2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    exact mul_le_mul this hG hG0 (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (by positivity) h3 N).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have hF : 2+C1*(1+kk^2*u) ≤ (2+C1)*(1+kk^2*u) := by
    nlinarith [mul_nonneg (mul_nonneg k0 k0) u0]
  have c := coarse_count_le n
  have F0 : 0 ≤ 2+C1*(1+kk^2*u) := by positivity
  calc (N:ℝ)*(2+C1*(1+kk^2*u)) ≤ ((C2+1)*(1+kk+kk^8*u^2))*((2+C1)*(1+kk^2*u)) :=
        mul_le_mul hN hF F0 (by positivity)
    _ = ((C2+1)*(2+C1))*((1+kk+kk^8*u^2)*(1+kk^2*u)) := by ring
    _ ≤ ((C2+1)*(2+C1))*(48*(1+kk^11*u^3)) := mul_le_mul_of_nonneg_left c (by positivity)
    _ = (48*((C2+1)*(2+C1)))*(1+kk^11*u^3) := by ring

/-- **`(3G_r)^i(3G_q)^l` at the paper's scales**: `i\le C_2(1+k)` rises of cost `\le e^{C_1(1+k^9u_*^2)}`,
`l\le k^8u_*^2+1` insertions of cost `\le e^{C_1(1+k^2u_*)}`. -/
theorem pow3_exp_le2 (n i l : ℕ) {Gr Gq C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hGr0 : 0 ≤ Gr) (hGq0 : 0 ≤ Gq)
    (hGr : Gr ≤ Real.exp (C1*(1+(cutDegree n:ℝ)^9*cutU n^2)))
    (hGq : Gq ≤ Real.exp (C1*(1+(cutDegree n:ℝ)^2*cutU n)))
    (hi : (i:ℝ) ≤ C2*(1+(cutDegree n:ℝ))) (hl : (l:ℝ) ≤ (cutDegree n:ℝ)^8*cutU n^2+1) :
    (3*Gr)^i*(3*Gq)^l ≤ Real.exp ((80*((C2+1)*(2+C1)))*(1+(cutDegree n:ℝ)^11*cutU n^3)) := by
  set kk := (cutDegree n:ℝ)
  set u := cutU n
  have k0 : 0 ≤ kk := Nat.cast_nonneg _
  have u0 : 0 ≤ u := cutU_nonneg _
  have h3e : (3:ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (1:ℝ)
    have h2 : Real.exp 2 = Real.exp 1^2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith
  have hr : 3*Gr ≤ Real.exp (2+C1*(1+kk^9*u^2)) := by
    rw [Real.exp_add]; exact mul_le_mul h3e hGr hGr0 (Real.exp_pos _).le
  have hq : 3*Gq ≤ Real.exp (2+C1*(1+kk^2*u)) := by
    rw [Real.exp_add]; exact mul_le_mul h3e hGq hGq0 (Real.exp_pos _).le
  have b3 : (3*Gr)^i*(3*Gq)^l ≤ Real.exp ((i:ℝ)*(2+C1*(1+kk^9*u^2))+(l:ℝ)*(2+C1*(1+kk^2*u))) := by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hr i) (pow_le_pow_left₀ (by positivity) hq l)
      (by positivity) (by positivity)
  refine b3.trans (Real.exp_le_exp.2 ?_)
  have c1 := count_k9_le n
  have c2 := coarse_count_le n
  have hF1 : 2+C1*(1+kk^9*u^2) ≤ (2+C1)*(1+kk^9*u^2) := by nlinarith [mul_nonneg (pow_nonneg k0 9) (pow_nonneg u0 2)]
  have hF2 : 2+C1*(1+kk^2*u) ≤ (2+C1)*(1+kk^2*u) := by nlinarith [mul_nonneg (mul_nonneg k0 k0) u0]
  have F1 : 0 ≤ 2+C1*(1+kk^9*u^2) := by positivity
  have F2 : 0 ≤ 2+C1*(1+kk^2*u) := by positivity
  have hi' : (i:ℝ) ≤ (C2+1)*(1+kk) := by nlinarith
  have hl' : (l:ℝ) ≤ 1+kk+kk^8*u^2 := by linarith
  have t1 : (i:ℝ)*(2+C1*(1+kk^9*u^2)) ≤ ((C2+1)*(2+C1))*(32*(1+kk^11*u^3)) :=
    calc (i:ℝ)*(2+C1*(1+kk^9*u^2)) ≤ ((C2+1)*(1+kk))*((2+C1)*(1+kk^9*u^2)) :=
          mul_le_mul hi' hF1 F1 (by positivity)
      _ = ((C2+1)*(2+C1))*((1+kk)*(1+kk^9*u^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by positivity)
  have t2 : (l:ℝ)*(2+C1*(1+kk^2*u)) ≤ (2+C1)*(48*(1+kk^11*u^3)) :=
    calc (l:ℝ)*(2+C1*(1+kk^2*u)) ≤ (1+kk+kk^8*u^2)*((2+C1)*(1+kk^2*u)) :=
          mul_le_mul hl' hF2 F2 (by positivity)
      _ = (2+C1)*((1+kk+kk^8*u^2)*(1+kk^2*u)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left c2 (by positivity)
  have : 0 ≤ (2+C1)*(1+kk^11*u^3) := by positivity
  nlinarith

end
end SlabHeat3D
