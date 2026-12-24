import SlabHeat3D.M4Ret2WtF

/-!
# M4, le:dir-return second line: sizes of the frozen pieces and the identity piece

`‖polMat σ‖≤\sup|σ|` (`polMat_norm_le`), and the identity piece `P=1` against its symbol `1`
satisfies the far and cut conditions of `ret2_fullF` trivially (`one_far`, `one_cut`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem mat_norm_of_vec {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ v : κ → ℝ,∑ x,(A *ᵥ v) x^2 ≤ S^2*∑ x,v x^2) : ‖A‖ ≤ S := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hS
  intro x
  change ‖toLpLin 2 2 A x‖ ≤ _
  rw [toLpLin_apply,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs,WithLp.ofLp_toLp]
  rw [← Real.sqrt_sq hS,← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (h _)

theorem polMat_norm_le {σ : SlabGrid n M × Bool → ℂ} {S : ℝ} (hS : ∀ β,‖σ β‖ ≤ S) (hS0 : 0 ≤ S) :
    ‖polMat σ‖ ≤ S :=
  mat_norm_of_vec _ hS0 (polMat_vec hS hS0)

theorem sampleC_one : sampleC (n:=n) (M:=M) (fun b => rcw (fun _ : SlabWave => (1:ℝ)))=fun _ => 1 := by
  funext β; simp [sampleC,rcw]

theorem one_far (k : ℕ) :
    ‖((1:Matrix J J ℝ)-polMat (sampleC (n:=n) (M:=M) (fun b => rcw (fun _ : SlabWave => (1:ℝ)))))*farP k‖=0 := by
  rw [sampleC_one,polMat_one',sub_self,zero_mul,norm_zero]

theorem one_cut {k' k : ℕ} (hk : k' ≤ k) :
    ((1:Matrix J J ℝ)-farP k')*1*farP k=0 := by
  rw [mul_one,sub_mul,one_mul,farP,farP,diagonal_mul_diagonal,sub_eq_zero]
  congr 1; funext z
  by_cases h : k<faceDepth (jSite z)
  · have : k'<faceDepth (jSite z) := lt_of_le_of_lt hk h
    simp [h,this]
  · simp [h]

theorem posJ_smul' (τ : ℝ) (g : ℝ → ℝ) : posJ (n:=n) (M:=M) (fun y => τ*g y)=τ • posJ g := by
  rw [posJ_diag,posJ_diag,← diagonal_smul]; rfl

variable {ι : Type}

/-- The position factors of the frozen form: `1` and `τ` times the cut factors of `[b]`. -/
def phiW (τ : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (t : ℝ) : Option ({i // i ∈ S} × Bool) → ℝ → ℝ
  | none => fun _ => 1
  | some p => fun y => τ*gB S c d t p y

/-- The frozen pieces: `1` and `\mathrm{realMat}\,F(\mathrm{midK}_1f_E)0`, `\mathrm{realMat}\,F\,0(\mathrm{midK}_1f_O)`. -/
def PW (F : Matrix I I ℝ) (S : Finset ι) (fE fO : ι → ℤ → Face M → ℝ) :
    Option ({i // i ∈ S} × Bool) → Matrix J J ℝ
  | none => 1
  | some p => if p.2 then realMat F 0 (midK n (fun _ => 1) (fO p.1.1)) else realMat F (midK n (fun _ => 1) (fE p.1.1)) 0

theorem frozen_sum (τ : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (t : ℝ) (F : Matrix I I ℝ)
    (fE fO : ι → ℤ → Face M → ℝ) :
    ∑ r,posJ (n:=n) (M:=M) (phiW τ S c d t r)*PW F S fE fO r=
      1+τ • ∑ i ∈ S,(posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*realMat F (midK n (fun _ => 1) (fE i)) 0+
        posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*realMat F 0 (midK n (fun _ => 1) (fO i))) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [phiW,PW,posJ_one,mul_one,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,posJ_smul',
    smul_mul_assoc,← smul_add,← Finset.smul_sum,gB]
  congr 2
  rw [← Finset.sum_coe_sort S]
  congr 1
  exact Finset.sum_congr rfl fun i _ => add_comm _ _

/-- **`S_0` against the frozen form**: `‖S_0-\sum_rφ_rP_r‖≤τ(K(1/n+ε)+|δ_b|‖X‖)`. -/
theorem S0_frozen {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ} (T0 : ℝ)
    {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ K : ℝ,0 ≤ K ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i)) →
    ∀ t ∈ Set.Icc 0 T0,∀ {τ : ℝ},0 ≤ τ → ∀ (δb : ℝ) (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),
    ‖(1+τ • (symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t+δb • X))-
      ∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M hν) S fE fO r‖ ≤ τ*(K*(1/n+ε))+τ*(|δb| *‖X‖) := by
  obtain ⟨K,hK,h⟩ := symA_frozen hν he00 S T0 hc A R
  refine ⟨K,hK,fun n M _ ε hε hs he hn fE fO hf t ht τ hτ δb X => ?_⟩
  rw [frozen_sum]
  have e : (1+τ • (symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t+δb • X))-
      (1+τ • ∑ i ∈ S,(posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*realMat (freeRoot n M hν) (midK n (fun _ => 1) (fE i)) 0+
        posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*realMat (freeRoot n M hν) 0 (midK n (fun _ => 1) (fO i))))=
      τ • (symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t-
        ∑ i ∈ S,(posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*realMat (freeRoot n M hν) (midK n (fun _ => 1) (fE i)) 0+
        posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*realMat (freeRoot n M hν) 0 (midK n (fun _ => 1) (fO i))))+
      τ • (δb • X) := by
    rw [smul_sub,smul_add]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hτ]
  have := h n M ε hε hs he hn hf t ht
  have := mul_le_mul_of_nonneg_left this hτ
  linarith

end
end SlabHeat3D
