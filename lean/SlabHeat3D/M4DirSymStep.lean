import SlabHeat3D.M4DirCoefT

/-!
# M4: a whole symbol on one leg at one time

directional.tex, le:dir-transport, one leg: for a finite family of terms `c_i(t,x)Ω^2E_i+d_i(t,x)ΩO_i`
with piecewise smooth position factors and point kernels, the realization `A_b(t)` with its homological
corrections, `nD_BA_b-∂_tA_b` is at most the readout `[v∂_xb]-[∂_tb]` plus the face band, the potential
tail, the small terms and a face weight, uniformly for `t∈[0,T_0]`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem bil_fsum {X ι : Type*} [Fintype X] (S : Finset ι) (A : ι → Matrix X X ℝ) (y z : X → ℝ) :
    bil (∑ i ∈ S,A i) y z=∑ i ∈ S,bil (A i) y z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bil]
  | insert a S ha ih => rw [sum_insert ha,sum_insert ha,bil_add,ih]

/-- The homological correction of one term. -/
def hcorr (ν : ℝ) (g1 h1 : ℝ → ℝ) (fE fO : ℤ → Face M → ℝ) : Matrix J J ℝ :=
  (1/4:ℝ) • ((Dm (n:=n) (M:=M) ν*physM (midK n (fun y => 1*clampF g1 y) (ndiff fE))
    (midK n (fun y => 1*clampF h1 y) (ndiff fO))*Dm ν*rotS-rotS*(Dm ν*physM (midK n (fun y => 1*clampF g1 y)
    (ndiff fE)) (midK n (fun y => 1*clampF h1 y) (ndiff fO))*Dm ν))*Wm ν)

/-- The transport readout `[v∂_xb]` of one term. -/
def rdX (ν : ℝ) (g1 h1 : ℝ → ℝ) (fE fO : ℤ → Face M → ℝ) : Matrix J J ℝ :=
  let σE : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
    (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1)
  let σO : SlabGrid n M × Bool → ℂ := fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
    (bareFrequency ν (gridPoint 0 β.1):ℂ))*(-(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*
      perHat (wrapP fO) β.1))
  (1/2:ℝ) • (posJ (fun y => 1*clampF g1 y)*polMat σE+polMat σE*posJ (fun y => 1*clampF g1 y))+
    (1/2:ℝ) • (posJ (fun y => 1*clampF h1 y)*polMat σO+polMat σO*posJ (fun y => 1*clampF h1 y))

/-- The frozen readout `[b]` of one term. -/
def rdZ (ν : ℝ) (g h : ℝ → ℝ) (fE fO : ℤ → Face M → ℝ) : Matrix J J ℝ :=
  let τE : SlabGrid n M × Bool → ℂ := fun β => (bareFrequency ν (gridPoint 0 β.1):ℂ)^2*perHat (wrapP fE) β.1
  let τO : SlabGrid n M × Bool → ℂ := fun β =>
    -(Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*perHat (wrapP fO) β.1)
  (1/2:ℝ) • (posJ (fun y => 1*clampF g y)*polMat τE+polMat τE*posJ (fun y => 1*clampF g y))+
    (1/2:ℝ) • (posJ (fun y => 1*clampF h y)*polMat τO+polMat τO*posJ (fun y => 1*clampF h y))

variable {ι : Type}

/-- **The realization of a symbol** at remaining time `t`, with its homological corrections. -/
def symA (U : Matrix I I ℝ) (ν : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (fE fO : ι → ℤ → Face M → ℝ)
    (t : ℝ) : Matrix J J ℝ :=
  ∑ i ∈ S,(realMat U (midK n (fun x => c i (t,x)) (fE i)) (midK n (fun x => d i (t,x)) (fO i))+
    (1/(n:ℝ)) • hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i))

/-- Its time derivative (on the pieces). -/
def symAt (U : Matrix I I ℝ) (ν T1 : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (fE fO : ι → ℤ → Face M → ℝ)
    (t : ℝ) : Matrix J J ℝ :=
  ∑ i ∈ S,(realMat U (midK n (fun x => cT T1 (c i) (t,x)) (fE i)) (midK n (fun x => cT T1 (d i) (t,x)) (fO i))+
    (1/(n:ℝ)) • hcorr ν (cX (cT T1 (c i)) t) (cX (cT T1 (d i)) t) (fE i) (fO i))

/-- The readout `[v∂_xb]-[∂_tb]`. -/
def symRD (ν T1 : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (fE fO : ι → ℤ → Face M → ℝ) (t : ℝ) :
    Matrix J J ℝ :=
  ∑ i ∈ S,(rdX ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)-
    rdZ ν (fun x => cT T1 (c i) (t,x)) (fun x => cT T1 (d i) (t,x)) (fE i) (fO i))

theorem drift_corr_split (Bg A H : Matrix J J ℝ) (hn : (n:ℝ) ≠ 0) :
    (n:ℝ) • (Bgᵀ*(A+(1/(n:ℝ)) • H)+(A+(1/(n:ℝ)) • H)*Bg)=(n:ℝ) • (Bgᵀ*A+A*Bg)+(Bgᵀ*H+H*Bg) := by
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have : (n:ℝ) • ((1/(n:ℝ)) • (Bgᵀ*H))=Bgᵀ*H := by rw [smul_smul,mul_one_div_cancel hn,one_smul]
  have h2 : (n:ℝ) • ((1/(n:ℝ)) • (H*Bg))=H*Bg := by rw [smul_smul,mul_one_div_cancel hn,one_smul]
  rw [show Bgᵀ*A+(1/(n:ℝ)) • (Bgᵀ*H)+(A*Bg+(1/(n:ℝ)) • (H*Bg))=
    (Bgᵀ*A+A*Bg)+((1/(n:ℝ)) • (Bgᵀ*H)+(1/(n:ℝ)) • (H*Bg)) by abel,smul_add (n:ℝ) (Bgᵀ*A+A*Bg),
    smul_add (n:ℝ) ((1/(n:ℝ)) • (Bgᵀ*H)),this,h2]

set_option maxHeartbeats 4000000 in
/-- **A whole symbol on one leg at one time** (le:dir-transport, one leg): for `t∈[0,T_0]`,
`⟨y,(nD_BA_b-∂_tA_b)y⟩≤⟨y,([v∂_xb]-[∂_tb])y⟩` plus the face band, the potential tail, the small terms and
a face weight, with constants independent of the slab, of `ε≤e_0`, of `δ` and of `t`. -/
theorem sym_step {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ} (T0 : ℝ)
    {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ α σ Kb Kt K0 Kf : ℝ,0<α ∧ 0<σ ∧ 0 ≤ Kb ∧ 0 ≤ Kt ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧
    ∀ {δ : ℝ},0<δ → ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i) ∧
      (∀ p x,fE i (-p) (-x)=fE i p x) ∧ ∀ p x,fO i (-p) (-x)=-fO i p x) →
    ∀ t ∈ Icc 0 T0,
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let Bg := (energyDriftMatrix U)ᵀ
    ∀ y : SlabCoord (Site n M) → ℝ,
      bil ((n:ℝ) • (Bgᵀ*symA U ν S c d fE fO t+symA U ν S c d fE fO t*Bg)-symAt U ν T1 S c d fE fO t) y y ≤
        bil (symRD ν T1 S c d fE fO t) y y+(n:ℝ)*Kb*wsum (bandW (R+1)) (dmv U y)+
        (n:ℝ)*ε*Kt*wsum (endWeight α) (dmv U y)+
        K0*(1/n+ε+δ+ε^2/δ)*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv U y))+
        Kf*(1+1/δ)*wsum (faceWt σ) y := by
  choose C1 hC1 hB1 using fun i => (piece_slice (hc i).1 T0).2
  choose C2 hC2 hB2 using fun i => (cT_slice (hc i).1 T0).2
  choose C3 hC3 hB3 using fun i => (piece_slice (hc i).2 T0).2
  choose C4 hC4 hB4 using fun i => (cT_slice (hc i).2 T0).2
  obtain ⟨Ct,hCtd⟩ : ∃ x : ℝ,x=∑ i ∈ S,(C1 i+C2 i+C3 i+C4 i) := ⟨_,rfl⟩
  have hle : ∀ i ∈ S,C1 i ≤ Ct ∧ C2 i ≤ Ct ∧ C3 i ≤ Ct ∧ C4 i ≤ Ct := by
    intro i hi
    have := single_le_sum (f:=fun i => C1 i+C2 i+C3 i+C4 i)
      (fun j _ => by have := hC1 j; have := hC2 j; have := hC3 j; have := hC4 j; positivity) hi
    have := hC1 i; have := hC2 i; have := hC3 i; have := hC4 i
    rw [hCtd]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨α,σ,Kb,Kt,K0,Kf,hα,hσ,hKb,hKt,hK0,hKf,ts⟩ := term_step hν he0 he00 Ct A R
  obtain ⟨k,hkd⟩ : ∃ x : ℝ,x=(S.card:ℝ) := ⟨_,rfl⟩
  have hk : 0 ≤ k := by rw [hkd]; positivity
  refine ⟨α,σ,k*Kb,k*Kt,k*K0,k*Kf,hα,hσ,by positivity,by positivity,by positivity,by positivity,?_⟩
  intro δ hδ n M _ ε hε hs heε hR fE fO hf t ht
  dsimp only
  intro y
  have hn : (n:ℝ) ≠ 0 := by have : 0<n := by omega
                            exact_mod_cast this.ne'
  -- the sum of the terms
  have hsplit : (n:ℝ) • (((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)ᵀ*
      symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t+
      symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t*
        (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)-
      symAt (hartreeEnergyRoot n M hν zero_le_one hε hs) ν T1 S c d fE fO t=
      ∑ i ∈ S,((n:ℝ) • (((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)ᵀ*
        realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => c i (t,x)) (fE i))
          (midK n (fun x => d i (t,x)) (fO i))+
        realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => c i (t,x)) (fE i))
          (midK n (fun x => d i (t,x)) (fO i))*(energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)+
        (((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)ᵀ*
          hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)+
          hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)*(energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)-
        (realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => cT T1 (c i) (t,x)) (fE i))
          (midK n (fun x => cT T1 (d i) (t,x)) (fO i))+
          (1/(n:ℝ)) • hcorr ν (cX (cT T1 (c i)) t) (cX (cT T1 (d i)) t) (fE i) (fO i))) := by
    simp only [symA,symAt,Finset.mul_sum,Finset.sum_mul,← sum_add_distrib,smul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [drift_corr_split _ _ _ hn]
  rw [hsplit,bil_fsum]
  have hR' : ∀ i ∈ S,bil ((n:ℝ) • (((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)ᵀ*
        realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => c i (t,x)) (fE i))
          (midK n (fun x => d i (t,x)) (fO i))+
        realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => c i (t,x)) (fE i))
          (midK n (fun x => d i (t,x)) (fO i))*(energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)+
        (((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)ᵀ*
          hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)+
          hcorr ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)*(energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)-
        (realMat (hartreeEnergyRoot n M hν zero_le_one hε hs) (midK n (fun x => cT T1 (c i) (t,x)) (fE i))
          (midK n (fun x => cT T1 (d i) (t,x)) (fO i))+
          (1/(n:ℝ)) • hcorr ν (cX (cT T1 (c i)) t) (cX (cT T1 (d i)) t) (fE i) (fO i))) y y ≤
      bil (rdX ν (cX (c i) t) (cX (d i) t) (fE i) (fO i)-
        rdZ ν (fun x => cT T1 (c i) (t,x)) (fun x => cT T1 (d i) (t,x)) (fE i) (fO i)) y y+
        ((n:ℝ)*Kb*wsum (bandW (R+1)) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)+
        (n:ℝ)*ε*Kt*wsum (endWeight α) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)+
        K0*(1/n+ε+δ+ε^2/δ)*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y))+
        Kf*(1+1/δ)*wsum (faceWt σ) y) := by
    intro i hi
    obtain ⟨l1,l2,l3,l4⟩ := hle i hi
    obtain ⟨pE,pO,sE,sO⟩ := hf i
    have dc := (piece_slice (hc i).1 T0).1 t
    have dd := (piece_slice (hc i).2 T0).1 t
    have dct := (cT_slice (hc i).1 T0).1 t
    have ddt := (cT_slice (hc i).2 T0).1 t
    have key := ts hδ n M ε hε hs heε hR (fun x => (dc x).1) (fun x => (dc x).2) (fun x => (dd x).1)
      (fun x => (dd x).2) (fun x => (dct x).1) (fun x => (dct x).2) (fun x => (ddt x).1) (fun x => (ddt x).2)
      (fun x hx => ⟨((hB1 i t ht x hx).1).trans l1,((hB1 i t ht x hx).2.1).trans l1,((hB1 i t ht x hx).2.2).trans l1,
        ((hB3 i t ht x hx).1).trans l3,((hB3 i t ht x hx).2.1).trans l3,((hB3 i t ht x hx).2.2).trans l3⟩)
      (fun x hx => ⟨((hB2 i t ht x hx).1).trans l2,((hB2 i t ht x hx).2.1).trans l2,((hB2 i t ht x hx).2.2).trans l2,
        ((hB4 i t ht x hx).1).trans l4,((hB4 i t ht x hx).2.1).trans l4,((hB4 i t ht x hx).2.2).trans l4⟩)
      pE pO sE sO y
    have e := key
    simp only [add_assoc] at e ⊢
    exact e
  refine (sum_le_sum hR').trans ?_
  rw [sum_add_distrib,← bil_fsum,sum_const,nsmul_eq_mul,← hkd]
  simp only [symRD]
  have e : k*((n:ℝ)*Kb*wsum (bandW (R+1)) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)+
        (n:ℝ)*ε*Kt*wsum (endWeight α) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)+
        K0*(1/n+ε+δ+ε^2/δ)*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y))+
        Kf*(1+1/δ)*wsum (faceWt σ) y)=
      (n:ℝ)*(k*Kb)*wsum (bandW (R+1)) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)+
        (n:ℝ)*ε*(k*Kt)*wsum (endWeight α) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y)+
        k*K0*(1/n+ε+δ+ε^2/δ)*(wsum (fun _ => 1) y+wsum (fun _ => 1) (dmv (hartreeEnergyRoot n M hν zero_le_one hε hs) y))+
        k*Kf*(1+1/δ)*wsum (faceWt σ) y := by ring
  rw [e]; simp only [add_assoc]; exact le_rfl

end
end SlabHeat3D
