import SlabHeat3D.M4Ret2CommE

/-!
# M4, (P2): the commutator `[J,φ]` against a bounded matrix, one leg

directional.tex (P2), second line of le:dir-return. The periodic generator `J` is exponentially local
(`perGen_entry`, from `bare_root_decay`), so `comm_exp` applies to `[J,φ]`. Against a bounded matrix
`H` (`‖Hv‖≤G_H‖v‖`), for every `ζ>0` there are `R,N,C` with
`|⟨v,[J,φ]Hv⟩|≤ζ‖v‖^2+C‖E_Rv‖^2` for `n≥N` (`comm_JH`), and the same on one leg of a tensor
(`comm_JH_ten`): the left factor carries the face band, the right one only `G_H`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor

theorem perGen_entry {ν : ℝ} (hν : 0<ν) :
    ∃ t>0,∃ L>0,∀ (n M : ℕ) [NeZero M] (x z : SlabCoord (Site n M)),
      |perGen ν n M x z| ≤ L*Real.exp (-t*torusSteps (jSite x) (jSite z)) := by
  obtain ⟨t,ht,L,hL,h⟩ := bare_root_decay hν
  refine ⟨t,ht,L,hL,fun n M _ x z => ?_⟩
  have hp : 0 ≤ L*Real.exp (-t*torusSteps (jSite x) (jSite z)) := by positivity
  rcases x with x|x <;> rcases z with z|z <;>
    simp only [perGen,freeDrift,transpose_apply,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,zero_apply,abs_zero,neg_apply,abs_neg,jSite,Sum.elim_inl,Sum.elim_inr,id] at hp ⊢
  · exact hp
  · rw [torusSteps_symm]; exact h n M z x
  · rw [torusSteps_symm]; exact h n M z x
  · exact hp

theorem bil_mulH {X : Type*} [Fintype X] (E H : Matrix X X ℝ) (v : X → ℝ) : bil (E*H) v v=bil E v (H *ᵥ v) := by
  unfold bil
  simp only [Matrix.mul_apply,mulVec,dotProduct,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

theorem faceBand_smul {n M : ℕ} [NeZero M] (R : ℕ) (c : ℝ) (w : SlabCoord (Site n M) → ℝ) :
    bil (faceBand (n:=n) (M:=M) R) (fun x => c*w x) (fun x => c*w x)=c^2*bil (faceBand R) w w := by
  rw [faceBand_eq,faceBand_eq,mul_sum]; exact sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 1000000 in
/-- **`[J,φ]` against a bounded matrix, one leg.** -/
theorem comm_JH {ν : ℝ} (hν : 0<ν) {L G GH : ℝ} (hL : 0 ≤ L) (hG0 : 0 ≤ G) (hGH : 0 ≤ GH) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧ ∀ n ≥ N,∀ M (_ : NeZero M) (g : ℝ → ℝ),
      (∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|g x-g y| ≤ L*|x-y|) → (∀ x ∈ Set.Icc (0:ℝ) 1,|g x| ≤ G) →
      ∀ H : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,(∀ v,∑ x,(H *ᵥ v) x^2 ≤ GH^2*∑ x,v x^2) →
      ∀ v,|bil ((posJ g*perGen ν n M-perGen ν n M*posJ g)*H) v v| ≤ ζ*∑ x,v x^2+C*bil (faceBand R) v v := by
  obtain ⟨t,ht,Lr,hLr,hP⟩ := perGen_entry hν
  set Ct := 2*(2*(1+1/(t/2)))^3
  have hCt : 0 ≤ Ct := by positivity
  set A := Lr*Ct
  have hA : 0 ≤ A := by positivity
  set K := 2*A*G*GH^2/ζ+1
  have hK1 : 1 ≤ K := by have : 0 ≤ 2*A*G*GH^2/ζ := by positivity
                         linarith
  have hK0 : 0<K := by linarith
  set a0 := ζ/(A*(K+GH^2)+1)
  have ha0 : 0<a0 := by positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (8*G/(t*a0))
  obtain ⟨N,hN⟩ := exists_nat_gt (2*R+2*L*R/a0+1)
  refine ⟨R,N,A*G*K,by positivity,fun n hn M _ g hgL hgb H hH v => ?_⟩
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by
    have : (0:ℝ) ≤ 2*R+2*L*R/a0 := by positivity
    linarith
  have hR2 : 2*R<n+1 := by
    have : (2*R:ℝ)<n+1 := by
      have : (0:ℝ) ≤ 2*L*R/a0 := by positivity
      linarith
    exact_mod_cast this
  set a := L*R/n+2*G*Real.exp (-(t/2)*R)
  have h1 : L*R/n ≤ a0/2 := by
    rw [div_le_iff₀ hn0]
    have : 2*L*R/a0 ≤ n := by linarith
    rw [div_le_iff₀ ha0] at this
    nlinarith
  have h2 : 2*G*Real.exp (-(t/2)*R) ≤ a0/2 := by
    have hx : 0 ≤ (t/2)*R := by positivity
    have e1 : Real.exp (-(t/2)*R) ≤ 1/((t/2)*R+1) := by
      rw [neg_mul,Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
    have e2 : 2*G*(1/((t/2)*R+1)) ≤ a0/2 := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 8*G<R*(t*a0) := by rwa [div_lt_iff₀ (by positivity)] at hR
      nlinarith
    calc _ ≤ 2*G*(1/((t/2)*R+1)) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ _ := e2
  have ha : a ≤ a0 := by linarith
  have ha00 : 0 ≤ a := by positivity
  set c := Real.sqrt K
  have hc : 0<c := Real.sqrt_pos.mpr hK0
  have hc2 : c^2=K := Real.sq_sqrt hK0.le
  rw [bil_mulH,← bil_scale _ hc.ne' v]
  have b := comm_exp hR2 hLr.le ht (hP n M) hL hG0 hgL hgb (fun x => c*v x) (fun x => c⁻¹*(H *ᵥ v) x)
  have e1 : ∑ x,(c*v x)^2=K*∑ x,v x^2 := by rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_pow,hc2]
  have e2 : ∑ x,(c⁻¹*(H *ᵥ v) x)^2=K⁻¹*∑ x,(H *ᵥ v) x^2 := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_pow,inv_pow,hc2]
  have e3 := faceBand_smul (n:=n) (M:=M) R c v
  rw [hc2] at e3
  have e4 := faceBand_le (n:=n) (M:=M) R (fun x => c⁻¹*(H *ᵥ v) x)
  rw [e2] at e4
  have hv0 : 0 ≤ ∑ x,v x^2 := sum_nonneg fun x _ => sq_nonneg _
  have hHv := hH v
  have hHv0 : 0 ≤ ∑ x,(H *ᵥ v) x^2 := sum_nonneg fun x _ => sq_nonneg _
  have hKi : 0<K⁻¹ := inv_pos.mpr hK0
  have hKi1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
  have hB0 : 0 ≤ bil (faceBand (n:=n) (M:=M) R) v v := by
    rw [faceBand_eq]; exact sum_nonneg fun x _ => mul_nonneg (fInd_nonneg _ x) (sq_nonneg _)
  have q1 : K⁻¹*∑ x,(H *ᵥ v) x^2 ≤ GH^2*∑ x,v x^2 := by
    calc _ ≤ 1*∑ x,(H *ᵥ v) x^2 := mul_le_mul_of_nonneg_right hKi1 hHv0
      _ ≤ _ := by linarith
  have q2 : K⁻¹*∑ x,(H *ᵥ v) x^2 ≤ K⁻¹*(GH^2*∑ x,v x^2) := mul_le_mul_of_nonneg_left hHv hKi.le
  have q3 : A*G*(K⁻¹*(GH^2*∑ x,v x^2)) ≤ (ζ/2)*∑ x,v x^2 := by
    have : A*G*GH^2*K⁻¹ ≤ ζ/2 := by
      rw [← div_eq_mul_inv,div_le_iff₀ hK0]
      simp only [K]
      rw [mul_add,mul_div_assoc']
      have : ζ/2*(2*A*G*GH^2)/ζ=A*G*GH^2 := by field_simp
      nlinarith [mul_nonneg (mul_nonneg hA hG0) (sq_nonneg GH)]
    nlinarith [mul_le_mul_of_nonneg_right this hv0]
  have q4 : A*(a*(1/2)*(K*∑ x,v x^2+K⁻¹*∑ x,(H *ᵥ v) x^2)) ≤ (ζ/2)*∑ x,v x^2 := by
    have s1 : K*∑ x,v x^2+K⁻¹*∑ x,(H *ᵥ v) x^2 ≤ (K+GH^2)*∑ x,v x^2 := by
      have : (K+GH^2)*∑ x,v x^2=K*∑ x,v x^2+GH^2*∑ x,v x^2 := by ring
      linarith
    have s2 : A*a*(K+GH^2) ≤ ζ := by
      have : A*(K+GH^2)*a ≤ A*(K+GH^2)*a0 := mul_le_mul_of_nonneg_left ha (by positivity)
      have e : A*(K+GH^2)*a0 ≤ ζ := by
        simp only [a0]; rw [mul_div_assoc',div_le_iff₀ (by positivity)]
        have : ζ*(A*(K+GH^2)+1)=A*(K+GH^2)*ζ+ζ := by ring
        linarith
      have : A*a*(K+GH^2)=A*(K+GH^2)*a := by ring
      linarith
    have s3 : 0 ≤ A*a*(1/2) := by positivity
    calc _ = A*a*(1/2)*(K*∑ x,v x^2+K⁻¹*∑ x,(H *ᵥ v) x^2) := by ring
      _ ≤ A*a*(1/2)*((K+GH^2)*∑ x,v x^2) := mul_le_mul_of_nonneg_left s1 s3
      _ = (1/2)*(A*a*(K+GH^2))*∑ x,v x^2 := by ring
      _ ≤ (1/2)*ζ*∑ x,v x^2 := by gcongr
      _ = _ := by ring
  rw [e1,e2,e3] at b
  set S := ∑ x,v x^2
  set SH := ∑ x,(H *ᵥ v) x^2
  set Bv := bil (faceBand (n:=n) (M:=M) R) v v
  set Bw := bil (faceBand (n:=n) (M:=M) R) (fun x => c⁻¹*(H *ᵥ v) x) (fun x => c⁻¹*(H *ᵥ v) x)
  have hAG : 0 ≤ A*G := mul_nonneg hA hG0
  have q5 : A*G*Bw ≤ (ζ/2)*S :=
    (mul_le_mul_of_nonneg_left (e4.trans q2) hAG).trans q3
  have b' : |bil (posJ g*perGen ν n M-perGen ν n M*posJ g) (fun x => c*v x) (fun x => c⁻¹*(H *ᵥ v) x)| ≤
      A*(a*(1/2)*(K*S+K⁻¹*SH))+A*G*K*Bv+A*G*Bw := by
    refine b.trans (le_of_eq ?_)
    simp only [A]; ring
  calc _ ≤ A*(a*(1/2)*(K*S+K⁻¹*SH))+A*G*K*Bv+A*G*Bw := b'
    _ ≤ (ζ/2)*S+A*G*K*Bv+(ζ/2)*S := by linarith
    _ = _ := by ring

/-- **A one-leg form bound lifts to one leg of a tensor** (fibrewise). -/
theorem form_lift {n M : ℕ} [NeZero M] (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {ζ C : ℝ} {R : ℕ}
    (h : ∀ v,|bil X v v| ≤ ζ*∑ x,v x^2+C*bil (faceBand (n:=n) (M:=M) R) v v)
    {j : ℕ} (i : Fin j) (Y : Ten (SlabCoord (Site n M)) j) :
    |inner ℝ Y (legOp X i Y)| ≤ ζ*‖Y‖^2+C*inner ℝ (legOp (faceBand R) i Y) Y := by
  have h' : ∀ v : SlabCoord (Site n M) → ℝ,|bil X v v-bil 0 v v| ≤ ζ*∑ x,v x^2+C*bil (faceBand (n:=n) (M:=M) R) v v := by
    intro v
    have : bil (0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) v v=0 := by simp [bil]
    rw [this,sub_zero]; exact h v
  have := fibre_lift X 0 h' i Y
  have z : legOp (0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) i=0 := by
    ext K a; simp
  rw [z,ContinuousLinearMap.zero_apply,inner_zero_left,sub_zero] at this
  rwa [real_inner_comm]

/-- **The derivative of the second-line correction, one leg**: with `K=∑_rφ_rH_r` and
`B=(energyDrift U)^T=J+P`, `D_BK+∑_rφ_r[J,H_r]=∑_r[φ_r,J]H_r+(P^TK+KP)`, so the commutator of the
second line of le:dir-return is cancelled by the correction up to `[φ,J]` (`comm_JH`) and the generator
perturbation (`pert_face`). -/
theorem corr_split {n M : ℕ} [NeZero M] {ν : ℝ} (hν : 0<ν) {U : Matrix (Site n M) (Site n M) ℝ} (hU : Uᵀ=U)
    {ι : Type*} [Fintype ι] (φ : ι → ℝ → ℝ) (H : ι → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    let K := ∑ r,posJ (n:=n) (M:=M) (φ r)*H r
    let B := (energyDriftMatrix U)ᵀ
    let P := rootPert (U-bareRoot ν n M)-faceGamma (n:=n) (M:=M)
    Bᵀ*K+K*B+∑ r,posJ (φ r)*(perGen ν n M*H r-H r*perGen ν n M)=
      ∑ r,(posJ (φ r)*perGen ν n M-perGen ν n M*posJ (φ r))*H r+(Pᵀ*K+K*P) := by
  intro K B P
  have hB : B=perGen ν n M+P := by
    simp only [B,P,perGen]; rw [driftT_split hU (bareRoot_symm hν)]; abel
  rw [hB,drift_splitJ (perGen_tr hν)]
  simp only [K,mul_sum,sum_mul,← sum_add_distrib]
  rw [← sum_sub_distrib,← sum_neg_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  noncomm_ring

end SlabHeat3D
