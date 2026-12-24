import SlabHeat3D.M4RetFaceMom

/-!
# M4: the weight of eq:dir-S as a quantized symbol

directional.tex, eq:dir-S and its preamble: "We write `[a]_i` for the symmetric product of the position
factors and the periodically sampled wave-number factors on leg `i`." Here: `[1]=I` (`quantSymC_one`),
`[·]` is additive over index sets and linear in the wave-number factor, and the readout symbols `τ_E,τ_O`
of `readout_term` are sampled real wave-number factors `Ω^2T_E` and `-sΩT_O` once the kernels are the
even/odd kernels of `T_E,T_O` (`tauE_sample`, `tauO_sample`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum ProdBasis
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem polMat_one' : polMat (n:=n) (M:=M) (fun _ => 1)=1 := by
  ext x y
  have h := pe_compl (n:=n) (M:=M) x y
  simp only [polMat,polMatC,one_mul,h]
  by_cases e : x=y <;> simp [e,Matrix.one_apply]

theorem posJ_one : posJ (n:=n) (M:=M) (fun _ => 1)=1 := by
  simp only [posJ,posMul,diagonal_one,fromBlocks_one]

theorem quantSymC_one : quantSymC (n:=n) (M:=M) (ι:=Unit) (fun _ _ => 1) (fun _ _ _ => 1)=1 := by
  unfold quantSymC
  have e : sampleSym (n:=n) (M:=M) (fun _ _ => (1:ℝ))=fun _ => 1 := by funext β; simp [sampleSym]
  simp only [e,polMat_one',posJ_one,Matrix.one_mul,univ_unique,sum_singleton]
  rw [← two_smul ℝ (1 : Matrix J J ℝ),smul_smul]; norm_num

theorem quantSymC_sum {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι → ℝ → ℝ) (A : ι → Bool → SlabWave → ℝ)
    (g' : κ → ℝ → ℝ) (A' : κ → Bool → SlabWave → ℝ) :
    quantSymC (n:=n) (M:=M) (Sum.elim g g') (Sum.elim A A')=quantSymC g A+quantSymC g' A' := by
  unfold quantSymC
  rw [Fintype.sum_sum_type]; rfl

theorem quantSymC_smulA {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (A : ι → Bool → SlabWave → ℝ) (c : ℝ) :
    quantSymC (n:=n) (M:=M) g (fun i s k => c*A i s k)=c • quantSymC g A := by
  unfold quantSymC
  rw [smul_sum]; refine sum_congr rfl fun i _ => ?_
  have e : sampleSym (n:=n) (M:=M) (fun s k => c*A i s k)=fun β => (c:ℂ)*sampleSym (A i) β := by
    funext β; simp [sampleSym]
  have e2 : polMat (n:=n) (M:=M) (fun β => (c:ℂ)*sampleSym (A i) β)=c • polMat (sampleSym (A i)) := polMat_rsmul _ _
  rw [e,e2,Matrix.mul_smul,Matrix.smul_mul,← smul_add,smul_comm]

/-- **The even readout symbol is a sampled real factor**: `Ω^2\hat f_E=Ω^2T_E`. -/
theorem tauE_sample {ν : ℝ} {fE : ℤ → Face M → ℝ} {TE : SlabWave → ℝ}
    (hE : ∀ k : SlabGrid n M,perHat (wrapP fE) k=TE (gwv k)) :
    (fun β : SlabGrid n M × Bool => (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)=
      sampleSym (fun _ k => om ν k^2*TE k) := by
  funext β
  simp only [sampleSym,hE,Complex.ofReal_mul,Complex.ofReal_pow]
  rfl

/-- **The odd readout symbol is a sampled real factor**: `-isΩ\hat f_O=-sΩT_O` for `\hat f_O=-iT_O`. -/
theorem tauO_sample {ν : ℝ} {fO : ℤ → Face M → ℝ} {TO : SlabWave → ℝ}
    (hO : ∀ k : SlabGrid n M,perHat (wrapP fO) k=-Complex.I*TO (gwv k)) :
    (fun β : SlabGrid n M × Bool =>
      -(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat (wrapP fO) β.1))=
      sampleSym (fun s k => -(waveSign s*om ν k*TO k)) := by
  funext β
  simp only [sampleSym,hO]
  have e : (bareFrequency ν (gridPoint 0 β.1):ℂ)=(om ν (gwv β.1):ℂ) := rfl
  rw [e]
  push_cast
  have : Complex.I*Complex.I=-1 := Complex.I_mul_I
  linear_combination ((waveSign β.2:ℂ)*(om ν (gwv β.1):ℂ)*(TO (gwv β.1):ℂ))*this

variable {ι : Type}

/-- The position factors of `[b]`: the clamped coefficients `c_i(t,·)` (even part) and `d_i(t,·)` (odd
part). -/
def gB (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (t : ℝ) : {i // i ∈ S} × Bool → ℝ → ℝ :=
  fun p => if p.2 then (fun y => 1*clampF (fun x => d p.1.1 (t,x)) y) else (fun y => 1*clampF (fun x => c p.1.1 (t,x)) y)

/-- The wave-number factors of `[b]`: `Ω^2T_E` and `-sΩT_O`. -/
def aB (ν : ℝ) (S : Finset ι) (TE TO : ι → SlabWave → ℝ) : {i // i ∈ S} × Bool → Bool → SlabWave → ℝ :=
  fun p => if p.2 then (fun s k => -(waveSign s*om ν k*TO p.1.1 k)) else (fun _ k => om ν k^2*TE p.1.1 k)

set_option maxHeartbeats 4000000 in
/-- **The realization of the symbol against `[b]`** (eq:dir-S preamble): on one leg,
`|⟨y,A_b(t)y⟩-⟨y,[b](t)y⟩|≤K_0(1/n+ε+δ)‖y‖^2+K_f(1+1/δ)‖y‖^2_{w_σ}`, uniformly in `t∈[0,T_0]`. -/
theorem symA_read {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ} (T0 : ℝ)
    {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ)
    (TE TO : ι → SlabWave → ℝ) :
    ∃ σ K0 Kf : ℝ,0<σ ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧
    ∀ {δ : ℝ},0<δ → ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
    ∀ t ∈ Set.Icc 0 T0,∀ y : SlabCoord (Site n M) → ℝ,
      |bil (symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t) y y-
        bil (quantSymC (gB S c d t) (aB ν S TE TO)) y y| ≤
      K0*(1/n+ε+δ)*wsum (fun _ => 1) y+Kf*(1+1/δ)*wsum (faceWt σ) y := by
  classical
  choose C1 hC1 hB1 using fun i => (piece_slice (hc i).1 T0).2
  choose C3 hC3 hB3 using fun i => (piece_slice (hc i).2 T0).2
  obtain ⟨C,hCd⟩ : ∃ x : ℝ,x=∑ i ∈ S,(C1 i+C3 i) := ⟨_,rfl⟩
  have hle : ∀ i ∈ S,C1 i ≤ C ∧ C3 i ≤ C := by
    intro i hi
    have := single_le_sum (f:=fun i => C1 i+C3 i) (fun j _ => by have := hC1 j; have := hC3 j; positivity) hi
    have := hC1 i; have := hC3 i
    rw [hCd]; constructor <;> linarith
  obtain ⟨σ,K0,Kf,hσ,hK0,hKf,rd⟩ := readout_term hν he0 he00 C A R
  obtain ⟨KA,hKA0,hKA⟩ := sym_norm hν he00 S T0 hc A R
  set m : ℝ := (S.card:ℝ)
  refine ⟨σ,m*(K0+KA),m*Kf,hσ,by positivity,by positivity,?_⟩
  intro δ hδ n M _ ε hε hs heε hR fE fO hf hTE hTO t ht y
  have hnr := (hKA n M ε hε hs heε hR hf t ht).2
  have hn0 : (0:ℝ)<n := by have : 0<n := by omega
                           exact_mod_cast this
  -- `[b]` as a sum over `S`
  have eB : quantSymC (n:=n) (M:=M) (gB S c d t) (aB ν S TE TO)=∑ i ∈ S,
      ((1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*polMat (sampleSym (fun _ k => om ν k^2*TE i k))+
        polMat (sampleSym (fun _ k => om ν k^2*TE i k))*posJ (fun y => 1*clampF (fun x => c i (t,x)) y))+
      (1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))+
        polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))*posJ (fun y => 1*clampF (fun x => d i (t,x)) y))) := by
    unfold quantSymC
    rw [Fintype.sum_prod_type,← Finset.sum_attach S]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [gB,aB,if_true,Bool.false_eq_true,if_false]
    abel
  unfold symA
  rw [eB,← bil_sub,← sum_sub_distrib,bil_fsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ i ∈ S,|bil (realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => c i (t,x)) (fE i))
      (midK n (fun x => d i (t,x)) (fO i))+(1/(n:ℝ)) • hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)-
      ((1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*polMat (sampleSym (fun _ k => om ν k^2*TE i k))+
        polMat (sampleSym (fun _ k => om ν k^2*TE i k))*posJ (fun y => 1*clampF (fun x => c i (t,x)) y))+
      (1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))+
        polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))*posJ (fun y => 1*clampF (fun x => d i (t,x)) y)))) y y| ≤
      (K0+KA)*(1/n+ε+δ)*wsum (fun _ => 1) y+Kf*(1+1/δ)*wsum (faceWt σ) y := by
    intro i hi
    obtain ⟨l1,l3⟩ := hle i hi
    obtain ⟨pE,pO⟩ := hf i
    have dc := (piece_slice (hc i).1 T0).1 t
    have dd := (piece_slice (hc i).2 T0).1 t
    have Rd := rd hδ n M ε hε hs heε hR (fun x => (dc x).1) (fun x => (dd x).1)
      (fun x hx => ⟨((hB1 i t ht x hx).1).trans l1,((hB1 i t ht x hx).2.1).trans l1,
        ((hB3 i t ht x hx).1).trans l3,((hB3 i t ht x hx).2.1).trans l3⟩) pE pO
    dsimp only at Rd
    rw [tauE_sample (hTE i),tauO_sample (hTO i)] at Rd
    have r := Rd y
    have hh := opn_bil_J ((1/(n:ℝ)) • hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)) y
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hh
    have W0 : 0 ≤ wsum (fun _ : Site n M => (1:ℝ)) y := wsum_nonneg' (fun _ => zero_le_one) y
    have q : 1/(n:ℝ)*‖hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)‖*wsum (fun _ => 1) y ≤
        KA*(1/n+ε+δ)*wsum (fun _ => 1) y := by
      have h1 := hnr i hi
      have : 1/(n:ℝ)*‖hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)‖ ≤ KA*(1/n+ε+δ) := by
        have : 0 ≤ 1/(n:ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left h1 this
        nlinarith
      exact mul_le_mul_of_nonneg_right this W0
    rw [bil_sub,bil_add]
    rw [bil_add] at r
    set X1 := bil (realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => c i (t,x)) (fE i))
      (midK n (fun x => d i (t,x)) (fO i))) y y
    set X2 := bil ((1/(n:ℝ)) • hcorr (n:=n) (M:=M) ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)) y y
    rw [bil_add]
    have := abs_add_le (X1-(bil ((1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*polMat (sampleSym (fun _ k => om ν k^2*TE i k))+
        polMat (sampleSym (fun _ k => om ν k^2*TE i k))*posJ (fun y => 1*clampF (fun x => c i (t,x)) y))) y y+
      bil ((1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))+
        polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))*posJ (fun y => 1*clampF (fun x => d i (t,x)) y))) y y)) X2
    have e : X1+X2-(bil ((1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*polMat (sampleSym (fun _ k => om ν k^2*TE i k))+
        polMat (sampleSym (fun _ k => om ν k^2*TE i k))*posJ (fun y => 1*clampF (fun x => c i (t,x)) y))) y y+
      bil ((1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))+
        polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))*posJ (fun y => 1*clampF (fun x => d i (t,x)) y))) y y)=
      (X1-(bil ((1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => c i (t,x)) y)*polMat (sampleSym (fun _ k => om ν k^2*TE i k))+
        polMat (sampleSym (fun _ k => om ν k^2*TE i k))*posJ (fun y => 1*clampF (fun x => c i (t,x)) y))) y y+
      bil ((1/2:ℝ) • (posJ (fun y => 1*clampF (fun x => d i (t,x)) y)*polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))+
        polMat (sampleSym (fun s k => -(waveSign s*om ν k*TO i k)))*posJ (fun y => 1*clampF (fun x => d i (t,x)) y))) y y))+X2 := by ring
    rw [e]
    have : K0*(1/n+ε+δ)*wsum (fun _ => 1) y+KA*(1/n+ε+δ)*wsum (fun _ => 1) y=(K0+KA)*(1/n+ε+δ)*wsum (fun _ => 1) y := by ring
    linarith
  refine (sum_le_sum each).trans (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul]; ring

end
end SlabHeat3D
