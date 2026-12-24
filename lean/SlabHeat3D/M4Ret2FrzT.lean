import SlabHeat3D.M4Ret2FrzS

/-!
# M4, le:dir-return second line: sizes of the position factors and the frozen pieces

For `t∈[0,T_0]` and `τ∈[0,1]` the factors `φ_r` of the frozen form are uniformly Lipschitz and
bounded on `[0,1]` (`phiW_ok`), so `‖P_{φ_r}‖≤G` (`posMul_norm_le`, `posJ_norm_le`); and
`‖P_r‖≤1+2u^2A+2uA` with `u` the bound of the root (`PW_norm_le`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem node_mem (l : ℕ) (hl : l ≤ n) : (l:ℝ)/n ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hl) (Nat.cast_nonneg _)⟩

theorem posMul_norm_le {c : ℝ → ℝ} {G : ℝ} (hG : 0 ≤ G) (h : ∀ x ∈ Icc (0:ℝ) 1,|c x| ≤ G) :
    ‖posMul (n:=n) (M:=M) c‖ ≤ G := by
  rw [posMul,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hG).2 fun l => ?_
  rw [Real.norm_eq_abs]
  exact h _ (node_mem _ (Nat.lt_succ_iff.mp l.1.isLt))

theorem posJ_norm_le {c : ℝ → ℝ} {G : ℝ} (hG : 0 ≤ G) (h : ∀ x ∈ Icc (0:ℝ) 1,|c x| ≤ G) :
    ‖posJ (n:=n) (M:=M) c‖ ≤ G := by
  rw [posJ_diag,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hG).2 fun z => ?_
  rw [Real.norm_eq_abs]
  exact h _ (node_mem _ (lay_le z))

theorem one_norm_le' : ‖(1:Matrix J J ℝ)‖ ≤ 1 := by
  rw [← diagonal_one,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => ?_
  simp

variable {ι : Type}

/-- **The position factors are uniformly Lipschitz and bounded.** -/
theorem phiW_ok (S : Finset ι) {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) :
    ∃ L G : ℝ,0 ≤ L ∧ 0 ≤ G ∧ ∀ t ∈ Icc 0 T0,∀ τ ∈ Icc (0:ℝ) 1,∀ r,
      (∀ x ∈ Icc (0:ℝ) 1,∀ y ∈ Icc (0:ℝ) 1,|phiW τ S c d t r x-phiW τ S c d t r y| ≤ L*|x-y|) ∧
      (∀ x ∈ Icc (0:ℝ) 1,|phiW τ S c d t r x| ≤ G) := by
  choose C1 hC1 hB1 using fun i => (piece_slice (hc i).1 T0).2
  choose C3 hC3 hB3 using fun i => (piece_slice (hc i).2 T0).2
  set C := ∑ i ∈ S,(C1 i+C3 i)
  have hle : ∀ i ∈ S,C1 i ≤ C ∧ C3 i ≤ C := by
    intro i hi
    have := single_le_sum (f:=fun i => C1 i+C3 i) (fun j _ => by have := hC1 j; have := hC3 j; positivity) hi
    have := hC1 i; have := hC3 i
    constructor <;> linarith
  have hC : 0 ≤ C := sum_nonneg fun i _ => by have := hC1 i; have := hC3 i; positivity
  refine ⟨C,1+C,hC,by positivity,fun t ht τ hτ r => ?_⟩
  rcases r with _ | ⟨⟨i,hi⟩,o⟩
  · exact ⟨fun x _ y _ => by simp [phiW]; positivity,fun x _ => by simp [phiW]; linarith⟩
  · have ab : ∀ (g : ℝ × ℝ → ℝ) (Cg : ℝ),(∀ t x,HasDerivAt (fun x => g (t,x)) (cX g t x) x) →
        (∀ x ∈ Icc (-1:ℝ) 2,|g (t,x)| ≤ Cg ∧ |cX g t x| ≤ Cg) → Cg ≤ C →
        (∀ x ∈ Icc (0:ℝ) 1,∀ y ∈ Icc (0:ℝ) 1,|τ*(1*clampF (fun x => g (t,x)) x)-τ*(1*clampF (fun x => g (t,x)) y)| ≤ C*|x-y|) ∧
        (∀ x ∈ Icc (0:ℝ) 1,|τ*(1*clampF (fun x => g (t,x)) x)| ≤ 1+C) := by
      intro g Cg hd hb hCg
      have l := clampF_lip01 (hd t) (C:=Cg) fun x hx => (hb x hx).2
      have b := clampF_bd (C:=Cg) fun x hx => (hb x hx).1
      refine ⟨fun x hx y hy => ?_,fun x _ => ?_⟩
      · rw [← mul_sub,abs_mul,abs_of_nonneg hτ.1]
        have := l x hx y hy
        have h0 := abs_nonneg (1*clampF (fun x => g (t,x)) x-1*clampF (fun x => g (t,x)) y)
        calc τ*|1*clampF (fun x => g (t,x)) x-1*clampF (fun x => g (t,x)) y| ≤ 1*(Cg*|x-y|) :=
              mul_le_mul hτ.2 this h0 zero_le_one
          _ ≤ C*|x-y| := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hCg (abs_nonneg _)
      · rw [abs_mul,abs_of_nonneg hτ.1,one_mul]
        have := b x
        nlinarith [abs_nonneg (clampF (fun x => g (t,x)) x),hτ.2]
    cases o
    · exact ab (c i) (C1 i) (fun t x => ((piece_slice (hc i).1 T0).1 t x).1)
        (fun x hx => ⟨(hB1 i t ht x hx).1,(hB1 i t ht x hx).2.1⟩) (hle i hi).1
    · exact ab (d i) (C3 i) (fun t x => ((piece_slice (hc i).2 T0).1 t x).1)
        (fun x hx => ⟨(hB3 i t ht x hx).1,(hB3 i t ht x hx).2.1⟩) (hle i hi).2

/-- **The frozen pieces are bounded.** -/
theorem PW_norm_le (S : Finset ι) {F : Matrix I I ℝ} {u A : ℝ} {R : ℕ} (hF : ‖F‖ ≤ u) (hA : 0 ≤ A)
    {fE fO : ι → ℤ → Face M → ℝ} (hf : ∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i)) (r : Option ({i // i ∈ S} × Bool)) :
    ‖PW F S fE fO r‖ ≤ 1+(2*(u*u*A)+2*(u*A)) := by
  have u0 : 0 ≤ u := (norm_nonneg _).trans hF
  have hq : 0 ≤ 2*(u*u*A)+2*(u*A) := by positivity
  rcases r with _ | ⟨⟨i,hi⟩,o⟩
  · exact one_norm_le'.trans (by linarith)
  · have hE : ‖midK n (fun _ => 1) (fE i)‖ ≤ A := by
      simpa using midK_norm_gm (n:=n) (gm_one (hf i).1)
    have hO : ‖midK n (fun _ => 1) (fO i)‖ ≤ A := by
      simpa using midK_norm_gm (n:=n) (gm_one (hf i).2)
    have z : ‖(0:Matrix I I ℝ)‖ ≤ A := by rw [norm_zero]; exact hA
    cases o
    · simp only [PW,Bool.false_eq_true,if_false]
      exact (realMat_norm_le hF hE z).trans (by linarith)
    · simp only [PW,if_true]
      exact (realMat_norm_le hF z hO).trans (by linarith)

end
end SlabHeat3D
