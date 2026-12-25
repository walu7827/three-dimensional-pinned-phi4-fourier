import SlabHeat3D.M4RetWeight

/-!
# M4: le:dir-return, first line, on one leg, for the weight of eq:dir-S

directional.tex, le:dir-return, first line, on `Y_h`: for `S=\frac12(S_w+S_w^T)`,
`S_w=I+τ(A_b(t)-C_nH_b+δ_b(B_1^{h_b})^TB_1^{h_b})`, and `a=1+τb`,
`|⟨v,SD_Tv⟩+⟨v,[λa]v⟩|≤(ζ+\text{tail}+\text{the }δ_b\text{ part})‖v‖^2+C‖E_Rv‖^2+C_1β‖v‖^2_{w}` (`ret_line1`).
`S-[a]` splits as `τ(A_b-[b])` (`symA_read`), `-τC_nH_b` (a face form by le:dir-boundary, and face
moments are local, `faceMom_local`) and the `δ_b` part, which is paid in operator norm (`ret_split`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum ProdBasis
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ι : Type}

theorem clampF_lip01 {g g1 : ℝ → ℝ} (hg : ∀ x,HasDerivAt g (g1 x) x) {C : ℝ}
    (hC : ∀ x ∈ Set.Icc (-1:ℝ) 2,|g1 x| ≤ C) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|1*clampF g x-1*clampF g y| ≤ C*|x-y| := fun x _ y _ => by
  rw [one_mul,one_mul]; exact clampF_lip hg hC x y

theorem aB_flip {ν : ℝ} (S : Finset ι) {TE TO : ι → SlabWave → ℝ} (hTE : ∀ i k,TE i (-k)=TE i k)
    (hTO : ∀ i k,TO i (-k)=-TO i k) (p : {i // i ∈ S} × Bool) (s : Bool) (k : SlabWave) :
    aB ν S TE TO p (!s) (-k)=aB ν S TE TO p s k := by
  have eo : om ν (-k)=om ν k := by
    show om ν (refl1 (refl2 (refl3 k)))=_
    rw [om_refl1,om_refl2,om_refl3]
  have ws : waveSign (!s)=-waveSign s := by cases s <;> simp [waveSign]
  unfold aB
  split_ifs
  · simp only [eo,ws,hTO]; ring
  · simp only [eo,hTE]

theorem aB_bound {ν : ℝ} (hν : 0<ν) (S : Finset ι) {TE TO : ι → SlabWave → ℝ} {BT : ℝ}
    (hB : ∀ i k,|TE i k| ≤ BT ∧ |TO i k| ≤ BT) (p : {i // i ∈ S} × Bool) (s : Bool) (k : SlabWave) :
    |aB ν S TE TO p s k| ≤ (Wν ν^2+Wν ν)*BT := by
  have o0 : 0 ≤ om ν k := (Real.sqrt_nonneg _)
  have o1 := om_le_W hν k
  have ws : |waveSign s|=1 := by cases s <;> simp [waveSign]
  have B0 : 0 ≤ BT := (abs_nonneg _).trans (hB p.1.1 k).1
  have W0 : 0 ≤ Wν ν := le_trans o0 o1
  unfold aB
  split_ifs
  · rw [abs_neg,abs_mul,abs_mul,ws,one_mul,abs_of_nonneg o0]
    have := mul_le_mul o1 (hB p.1.1 k).2 (abs_nonneg _) W0
    nlinarith [sq_nonneg (Wν ν)]
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have : om ν k^2 ≤ Wν ν^2 := pow_le_pow_left₀ o0 o1 2
    have := mul_le_mul this (hB p.1.1 k).1 (abs_nonneg _) (sq_nonneg _)
    nlinarith

theorem wsum_jSite (ρ : I → ℝ) (y : J → ℝ) : wsum ρ y=∑ x,ρ (jSite x)*y x^2 := by
  simp only [wsum,Fintype.sum_sum_type,jSite,Sum.elim_inl,Sum.elim_inr,id]

theorem faceWt_sum_mono {σ s : ℝ} (h : σ ≤ s) (y : J → ℝ) :
    ∑ x,faceWt s (jSite x)*y x^2 ≤ ∑ x,faceWt σ (jSite x)*y x^2 :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (exp_face_le h _) (sq_nonneg _)

/-- **Face moments up to order `L`** are paid by one face weight and a relative `ε^2` part. -/
theorem faceMom_sum {ν : ℝ} (hν : 0<ν) : ∃ t K γ : ℝ,0<t ∧ 1 ≤ K ∧ 1 ≤ γ ∧
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),0<n → ∀ (L : ℕ) (y : SlabCoord (Site n M) → ℝ),
      ∑ l ∈ range L,faceMom (hartreeEnergyRoot n M hν zero_le_one hε hs) y l^2 ≤
        2*L*K^L*(∑ x,faceWt (t/2) (jSite x)*y x^2+L*(rootShiftC ν ε)^2*γ^(2*L)*∑ x,y x^2) := by
  obtain ⟨t,K,γ,ht,hK,hγ,h⟩ := faceMom_local hν
  refine ⟨t,K,γ,ht,hK,hγ,fun n M _ ε hε hs hn L y => ?_⟩
  set W := ∑ x,faceWt (t/2) (jSite x)*y x^2
  set Q := ∑ x : SlabCoord (Site n M),y x^2
  set r := rootShiftC ν ε
  have hW : 0 ≤ W := sum_nonneg fun x _ => mul_nonneg (faceWt_nonneg _ _) (sq_nonneg _)
  have hQ : 0 ≤ Q := sum_nonneg fun x _ => sq_nonneg _
  have each : ∀ l ∈ range L,faceMom (hartreeEnergyRoot n M hν zero_le_one hε hs) y l^2 ≤
      2*K^L*(W+L*r^2*γ^(2*L)*Q) := by
    intro l hl
    have hlL : l ≤ L := (mem_range.mp hl).le
    refine (h n M ε hε hs hn l y).trans ?_
    have k1 : K^l ≤ K^L := pow_le_pow_right₀ hK hlL
    have k2 : γ^(2*l) ≤ γ^(2*L) := pow_le_pow_right₀ hγ (by omega)
    have k3 : (l:ℝ) ≤ L := by exact_mod_cast hlL
    have g0 : 0 ≤ γ^(2*l) := pow_nonneg (by linarith) _
    have p0 : 0 ≤ (l:ℝ)*r^2*γ^(2*l)*Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg l) (sq_nonneg r)) g0) hQ
    have k4 : (l:ℝ)*r^2*γ^(2*l)*Q ≤ L*r^2*γ^(2*L)*Q := by
      have a1 : (l:ℝ)*r^2 ≤ L*r^2 := mul_le_mul_of_nonneg_right k3 (sq_nonneg r)
      have a2 : (l:ℝ)*r^2*γ^(2*l) ≤ L*r^2*γ^(2*L) :=
        mul_le_mul a1 k2 g0 (mul_nonneg (Nat.cast_nonneg L) (sq_nonneg r))
      exact mul_le_mul_of_nonneg_right a2 hQ
    have k5 : 0 ≤ K^l := pow_nonneg (by linarith) _
    calc 2*K^l*(W+l*r^2*γ^(2*l)*Q) ≤ 2*K^L*(W+l*r^2*γ^(2*l)*Q) := by
          have := mul_le_mul_of_nonneg_right k1 (add_nonneg hW p0); linarith
      _ ≤ 2*K^L*(W+L*r^2*γ^(2*L)*Q) := by
          have : 0 ≤ K^L := pow_nonneg (by linarith) _
          have := mul_le_mul_of_nonneg_left k4 this; linarith
  refine (sum_le_sum each).trans (le_of_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]; ring

/-- The weight minus its `δ_b` part and `[a]=I+τ[b]` is `τ` times the symmetrized realization error. -/
theorem weight_mat {SA Hb E Bq : Matrix J J ℝ} (hHb : Hbᵀ=Hb) (hE : Eᵀ=E) (τ Cn : ℝ) :
    (1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ)-τ • E-(1+τ • Bq)=
      τ • ((1/2:ℝ) • (SA+SAᵀ)-Cn • Hb-Bq) := by
  rw [transpose_add,transpose_one,transpose_smul,transpose_add,transpose_sub,transpose_smul,hHb,hE]
  module

/-- `[a]=[1]+τ[b]` as one quantized symbol. -/
theorem quant_weight {κ : Type} [Fintype κ] (g : κ → ℝ → ℝ) (A : κ → Bool → SlabWave → ℝ) (τ : ℝ) :
    quantSymC (n:=n) (M:=M) (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) g)
      (Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun p s k => τ*A p s k))=1+τ • quantSymC g A := by
  rw [quantSymC_sum,quantSymC_one,quantSymC_smulA]

/-- The position factors of `[a]` are Lipschitz and bounded on `[0,1]`, uniformly in `t∈[0,T_0]`. -/
theorem gB_reg (S : Finset ι) {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) : ∃ C : ℝ,0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T0,
    (∀ p,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,
      |Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t) p x-Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t) p y| ≤
        C*|x-y|) ∧
    (∀ p,∀ x ∈ Set.Icc (0:ℝ) 1,|Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t) p x| ≤ max 1 C) := by
  classical
  choose C1 hC1 hB1 using fun i => (piece_slice (hc i).1 T0).2
  choose C3 hC3 hB3 using fun i => (piece_slice (hc i).2 T0).2
  obtain ⟨C,hCd⟩ : ∃ x : ℝ,x=∑ i ∈ S,(C1 i+C3 i) := ⟨_,rfl⟩
  have hle : ∀ i ∈ S,C1 i ≤ C ∧ C3 i ≤ C := by
    intro i hi
    have := single_le_sum (f:=fun i => C1 i+C3 i) (fun j _ => by have := hC1 j; have := hC3 j; positivity) hi
    have := hC1 i; have := hC3 i
    rw [hCd]; constructor <;> linarith
  have hC0 : 0 ≤ C := by rw [hCd]; exact sum_nonneg fun j _ => by have := hC1 j; have := hC3 j; positivity
  refine ⟨C,hC0,fun t ht => ⟨?_,?_⟩⟩
  · rintro (u|⟨⟨i,hi⟩,b⟩) x hx y hy
    · simp only [Sum.elim_inl,sub_self,abs_zero]; positivity
    · obtain ⟨l1,l3⟩ := hle i hi
      cases b
      · simp only [Sum.elim_inr,gB,Bool.false_eq_true,if_false]
        exact clampF_lip01 (fun x => ((piece_slice (hc i).1 T0).1 t x).1)
          (fun x hx => ((hB1 i t ht x hx).2.1).trans l1) x hx y hy
      · simp only [Sum.elim_inr,gB,if_true]
        exact clampF_lip01 (fun x => ((piece_slice (hc i).2 T0).1 t x).1)
          (fun x hx => ((hB3 i t ht x hx).2.1).trans l3) x hx y hy
  · rintro (u|⟨⟨i,hi⟩,b⟩) x hx
    · simp
    · obtain ⟨l1,l3⟩ := hle i hi
      have mem : x ∈ Set.Icc (-1:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
      cases b
      · simp only [Sum.elim_inr,gB,Bool.false_eq_true,if_false,one_mul,clampF_eq _ mem]
        exact ((hB1 i t ht x mem).1.trans l1).trans (le_max_right _ _)
      · simp only [Sum.elim_inr,gB,if_true,one_mul,clampF_eq _ mem]
        exact ((hB3 i t ht x mem).1.trans l3).trans (le_max_right _ _)

set_option maxHeartbeats 8000000 in
/-- **le:dir-return, first line, on one leg, for the weight of eq:dir-S.** With
`S_w=I+τ(A_b(t)-C_nH_b+E)`, `S=\frac12(S_w+S_w^T)` and `[a]=[1]+τ[b]`:
`|⟨v,SD_Tv⟩+⟨v,[λa]v⟩|≤(ζ+\text{tail}(T)+\frac{τe_E}2(1+B_d^2))‖v‖^2+C‖E_Rv‖^2+C_1τK_1(1+1/δ)‖v‖^2_{w_σ}`,
for every `t∈[0,T_0]`, once `τK_1(1/n+ε+δ+ε^2)≤α_0`. Here `H_b` is any symmetric matrix with the two
bounds of le:dir-boundary and `E` any symmetric matrix of norm `e_E` (the `δ_b` part). -/
theorem ret_weight_leg {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ}
    (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ)
    (TE TO : ι → SlabWave → ℝ) (hTE : ∀ i k,TE i (-k)=TE i k) (hTO : ∀ i k,TO i (-k)=-TO i k)
    {BT : ℝ} (hBT : ∀ i k,|TE i k| ≤ BT ∧ |TO i k| ≤ BT)
    {τ1 Cn KH : ℝ} (hτ1 : 0 ≤ τ1) (hCn : 0 ≤ Cn) (hKH : 0 ≤ KH) (L : ℕ) {Bd : ℝ} (hBd0 : 0 ≤ Bd)
    (hBd : ∀ T : ℝ,0 ≤ T → ∀ k s,‖dT ν T k s‖ ≤ Bd) :
    ∃ σ K1 Bs G D : ℝ,0<σ ∧ 0 ≤ K1 ∧ 0 ≤ Bs ∧ 0 ≤ D ∧ ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ →
    ∃ Rr N : ℕ,∃ C C1 α0 : ℝ,0 ≤ C ∧ 0 ≤ C1 ∧ 0<α0 ∧
    ∀ n ≥ N,∀ (M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
    ∀ (Hb E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),Hbᵀ=Hb → Eᵀ=E →
    (∀ x z,|bil Hb x z| ≤ (KH/2)*(∑ w,x w^2+∑ w,z w^2)) →
    (∀ y,|bil Hb y y| ≤ KH*∑ l ∈ range L,faceMom (hartreeEnergyRoot n M hν zero_le_one hε hs) y l^2) →
    ∀ {eE : ℝ},0 ≤ eE → (∀ x z,|bil E x z| ≤ (eE/2)*(∑ w,x w^2+∑ w,z w^2)) →
    ∀ {τ δ : ℝ},0 ≤ τ → τ ≤ τ1 → 0<δ → τ*K1*(1/n+ε+δ+ε^2) ≤ α0 →
    ∀ t ∈ Set.Icc 0 T0,∀ v : SlabCoord (Site n M) → ℝ,
    |bil ((1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t-Cn • Hb+E))ᵀ)*DT ν T) v v+
      bil (quantSymC (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t))
        (fun p s k => Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) p s k*
          loss208 ν k)) v v| ≤
      (ζ+(1+2*(S.card:ℝ))*((Bs*(D*(1+T)^(-(1:ℝ)/6))/2)*(1+G^2))+(τ*eE/2)*(1+Bd^2))*∑ x,v x^2+
        C*bil (faceBand Rr) v v+C1*(τ*K1*(1+1/δ))*∑ x,faceWt σ (jSite x)*v x^2 := by
  classical
  obtain ⟨σ1,K0,Kf,hσ1,hK0,hKf,rd⟩ := symA_read hν he0 he00 S T0 hc A R TE TO
  obtain ⟨KA,hKA0,hKA⟩ := sym_norm hν he00 S T0 hc A R
  obtain ⟨t',K,γ,ht',hK,hγ,fm⟩ := faceMom_sum hν
  obtain ⟨CL,hCL,hreg⟩ := gB_reg S T0 hc
  set m : ℝ := (S.card:ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  set Bb := max ((Wν ν^2+Wν ν)*BT) 0
  have hBb : 0 ≤ Bb := le_max_right _ _
  set Gb := max 1 CL
  have hGb : 0 ≤ Gb := zero_le_one.trans (le_max_left _ _)
  set cb := (2*m)*((Bb/2)*(1+Gb^2))
  have hcb : 0 ≤ cb := by positivity
  set Eb := τ1*(KA+Cn*KH+cb)
  have hEb : 0 ≤ Eb := by positivity
  set Bs := max 1 (τ1*Bb)
  have hBs : 0 ≤ Bs := zero_le_one.trans (le_max_left _ _)
  set σ := min σ1 (t'/2)
  have hσ : 0<σ := lt_min hσ1 (by linarith)
  set P := 2*(L:ℝ)*K^L
  have hP : 0 ≤ P := by have : 0 ≤ K^L := pow_nonneg (by linarith) _; positivity
  set cr := (3*(1/ν^2)/(2*ν))^2
  have hcr : 0 ≤ cr := sq_nonneg _
  have hγL : 0 ≤ γ^(2*L) := pow_nonneg (by linarith) _
  set K1 := K0+Kf+Cn*KH*P*(1+L*cr*γ^(2*L))
  have hK1 : 0 ≤ K1 := by positivity
  obtain ⟨D,hD,h2⟩ :=
    ret_split (ι:=Unit ⊕ ({i // i ∈ S} × Bool)) hν hCL hGb hBs hσ.le hEb hBd0 hBd
  refine ⟨σ,K1,Bs,Gb,D,hσ,hK1,hBs,hD,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨Rr,N,C,C1,α0,hC,hC1,hα0,h⟩ := h2 hT hζ
  refine ⟨Rr,N,C,C1,α0,hC,hC1,hα0,?_⟩
  intro n hn M _ ε hε hs heε hR fE fO hf hfE hfO Hb E hHb hE hHo hHf eE heE hEo τ δ hτ hττ hδ hα t ht v
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set SA := symA U ν S c d fE fO t
  set Bq := quantSymC (n:=n) (M:=M) (gB S c d t) (aB ν S TE TO)
  have hn0 : 0<n := by omega
  have hBq : Bqᵀ=Bq := quantSymC_tr _ _
  have hSA := (hKA n M ε hε hs heε hR hf t ht).1
  -- the symbol factors
  have hA1 : ∀ p s k,Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) p (!s) (-k)=
      Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) p s k := by
    rintro (u|q) s k
    · rfl
    · simp only [Sum.elim_inr]; rw [aB_flip S hTE hTO]
  have hab : ∀ q s k,|aB ν S TE TO q s k| ≤ Bb := fun q s k => (aB_bound hν S hBT q s k).trans (le_max_left _ _)
  have hA2 : ∀ p s k,|Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) p s k| ≤ Bs := by
    rintro (u|q) s k
    · simp only [Sum.elim_inl,abs_one]; exact le_max_left _ _
    · simp only [Sum.elim_inr]
      rw [abs_mul,abs_of_nonneg hτ]
      have := mul_le_mul hττ (hab q s k) (abs_nonneg _) hτ1
      exact this.trans (le_max_right _ _)
  have hgb : ∀ q,∀ x ∈ Set.Icc (0:ℝ) 1,|gB S c d t q x| ≤ Gb := fun q x hx => (hreg t ht).2 (Sum.inr q) x hx
  have qform : ∀ y,|bil Bq y y| ≤ cb*∑ x,y x^2 := fun y => by
    have := quantSymC_bil_le (n:=n) (M:=M) (gB S c d t) hgb (aB ν S TE TO) hBb hab y
    have e : (Fintype.card ({i // i ∈ S} × Bool):ℝ)=2*m := by
      simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]; push_cast; ring
    rw [e] at this; exact this
  have qbil : ∀ x z,|bil Bq x z| ≤ (cb/2)*(∑ w,x w^2+∑ w,z w^2) := fun x z => by
    have := pol_le hBq (α:=cb) (β:=0) (fun _ => 0) (fun y => by rw [zero_mul,add_zero]; exact qform y) x z
    simp only [zero_mul,add_zero] at this; linarith
  have eq_mat := weight_mat (SA:=SA) (Bq:=Bq) hHb hE τ Cn
  have qw := quant_weight (n:=n) (M:=M) (gB S c d t) (aB ν S TE TO) τ
  -- the form bound
  have hQ : ∀ y,|bil ((1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ)-τ • E-
      quantSymC (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t))
        (Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k))) y y| ≤
      τ*K1*(1/n+ε+δ+ε^2)*∑ x,y x^2+τ*K1*(1+1/δ)*∑ x,faceWt σ (jSite x)*y x^2 := by
    intro y
    rw [qw,eq_mat,bil_smul,bil_sub,bil_sub,bil_symm_part,bil_smul]
    set Q := ∑ x,y x^2
    set Wσ := ∑ x,faceWt σ (jSite x)*y x^2
    have hQ0 : 0 ≤ Q := sum_nonneg fun x _ => sq_nonneg _
    have hW0 : 0 ≤ Wσ := sum_nonneg fun x _ => mul_nonneg (faceWt_nonneg _ _) (sq_nonneg _)
    have r1 := rd hδ n M ε hε hs heε hR hf hfE hfO t ht y
    rw [wsum_one_eq,wsum_jSite] at r1
    have m1 := faceWt_sum_mono (min_le_left σ1 (t'/2)) y
    have hKf' : 0 ≤ Kf*(1+1/δ) := by positivity
    have e1 : |bil SA y y-bil Bq y y| ≤ K0*(1/n+ε+δ)*Q+Kf*(1+1/δ)*Wσ := by
      have := mul_le_mul_of_nonneg_left m1 hKf'; linarith
    have f1 := fm n M ε hε hs hn0 L y
    have m2 := faceWt_sum_mono (min_le_right σ1 (t'/2)) y
    have er : rootShiftC ν ε^2=cr*ε^2 := by unfold rootShiftC; ring
    rw [er] at f1
    have e2 : |bil Hb y y| ≤ KH*P*Wσ+KH*P*(L*cr*γ^(2*L))*ε^2*Q := by
      have a := hHf y
      have b : ∑ l ∈ range L,faceMom U y l^2 ≤ P*Wσ+P*(L*cr*γ^(2*L))*ε^2*Q := by
        refine f1.trans ?_
        have := mul_le_mul_of_nonneg_left m2 hP
        nlinarith
      have := mul_le_mul_of_nonneg_left b hKH
      linarith
    have s0 : 0 ≤ 1/(n:ℝ)+ε+δ := by positivity
    have d1 : (1:ℝ) ≤ 1+1/δ := by have : 0 ≤ 1/δ := by positivity
                                  linarith
    have inner : |bil SA y y-bil Bq y y|+Cn*|bil Hb y y| ≤ K1*(1/n+ε+δ+ε^2)*Q+K1*(1+1/δ)*Wσ := by
      have c1 := mul_le_mul_of_nonneg_left e2 hCn
      have g1 : K0*(1/n+ε+δ)*Q ≤ K1*(1/n+ε+δ)*Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ Cn*KH*P*(1+L*cr*γ^(2*L)) := by positivity
          linarith) s0) hQ0
      have g2 : Cn*(KH*P*(L*cr*γ^(2*L)))*ε^2*Q ≤ K1*ε^2*Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ Cn*KH*P := by positivity
          have : Cn*(KH*P*(L*cr*γ^(2*L)))=Cn*KH*P*(L*cr*γ^(2*L)) := by ring
          nlinarith) (sq_nonneg ε)) hQ0
      have g3 : (Kf+Cn*KH*P)*(1+1/δ)*Wσ ≤ K1*(1+1/δ)*Wσ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ Cn*KH*P*(L*cr*γ^(2*L)) := by positivity
          nlinarith) (by linarith)) hW0
      have g4 : Cn*KH*P*Wσ ≤ Cn*KH*P*(1+1/δ)*Wσ := by
        have : 0 ≤ Cn*KH*P := by positivity
        have := mul_le_mul_of_nonneg_left d1 this
        exact mul_le_mul_of_nonneg_right (by linarith) hW0
      nlinarith
    have tri : |τ*(bil SA y y-Cn*bil Hb y y-bil Bq y y)| ≤ τ*(|bil SA y y-bil Bq y y|+Cn*|bil Hb y y|) := by
      rw [abs_mul,abs_of_nonneg hτ]
      refine mul_le_mul_of_nonneg_left ?_ hτ
      have := abs_sub (bil SA y y-bil Bq y y) (Cn*bil Hb y y)
      rw [abs_mul,abs_of_nonneg hCn] at this
      have e : bil SA y y-Cn*bil Hb y y-bil Bq y y=bil SA y y-bil Bq y y-Cn*bil Hb y y := by ring
      rw [e]; exact this
    refine tri.trans ?_
    have := mul_le_mul_of_nonneg_left inner hτ
    linarith
  -- the operator bound
  have hEb' : ∀ x z,|bil ((1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ)-τ • E-
      quantSymC (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t))
        (Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k))) x z| ≤
      (Eb/2)*(∑ w,x w^2+∑ w,z w^2) := by
    intro x z
    rw [qw,eq_mat,bil_smul,bil_sub,bil_sub,bil_smul,bil_add,bil_transpose,bil_smul]
    set X := ∑ w,x w^2+∑ w,z w^2
    have hX : 0 ≤ X := add_nonneg (sum_nonneg fun w _ => sq_nonneg _) (sum_nonneg fun w _ => sq_nonneg _)
    have a1 := opn_bil_gen SA x z
    have a2 := opn_bil_gen SA z x
    have a3 : (‖SA‖/2)*X ≤ (KA/2)*X := mul_le_mul_of_nonneg_right (by linarith) hX
    have a4 : (‖SA‖/2)*(∑ w,z w^2+∑ w,x w^2) ≤ (KA/2)*X := by
      have e : ∑ w,z w^2+∑ w,x w^2=X := add_comm _ _
      rw [e]; exact a3
    have b1 := hHo x z
    have b2 := qbil x z
    have inner : |1/2*(bil SA x z+bil SA z x)-Cn*bil Hb x z-bil Bq x z| ≤ ((KA+Cn*KH+cb)/2)*X := by
      have c1 := mul_le_mul_of_nonneg_left b1 hCn
      have t1 := abs_sub (1/2*(bil SA x z+bil SA z x)-Cn*bil Hb x z) (bil Bq x z)
      have t2 := abs_sub (1/2*(bil SA x z+bil SA z x)) (Cn*bil Hb x z)
      have t3 : |1/2*(bil SA x z+bil SA z x)| ≤ 1/2*(|bil SA x z|+|bil SA z x|) := by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      rw [abs_mul Cn,abs_of_nonneg hCn] at t2
      nlinarith
    rw [abs_mul,abs_of_nonneg hτ]
    have := mul_le_mul_of_nonneg_left inner hτ
    have h2 : τ*(((KA+Cn*KH+cb)/2)*X) ≤ τ1*(((KA+Cn*KH+cb)/2)*X) :=
      mul_le_mul_of_nonneg_right hττ (by positivity)
    have : Eb/2*X=τ1*(((KA+Cn*KH+cb)/2)*X) := by ring
    linarith
  have hE2b : ∀ x z,|bil (τ • E) x z| ≤ (τ*eE/2)*(∑ w,x w^2+∑ w,z w^2) := fun x z => by
    rw [bil_smul,abs_mul,abs_of_nonneg hτ]
    have := mul_le_mul_of_nonneg_left (hEo x z) hτ
    linarith
  have hSs : ((1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ))ᵀ=
      (1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ) := by
    rw [transpose_smul,transpose_add,transpose_transpose,add_comm]
  have hE2 : (τ • E)ᵀ=τ • E := by rw [transpose_smul,hE]
  have hα0' : 0 ≤ τ*K1*(1/n+ε+δ+ε^2) := by positivity
  have hβ : 0 ≤ τ*K1*(1+1/δ) := by positivity
  have k := h (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t)) (hreg t ht).1 (hreg t ht).2
    (Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k)) hA1 hA2 n hn M ‹_›
    _ (τ • E) hSs hE2 hα0' hα hβ (mul_nonneg hτ heE) hQ hEb' hE2b v
  have hcard : (Fintype.card (Unit ⊕ ({i // i ∈ S} × Bool)):ℝ)=1+2*(S.card:ℝ) := by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    push_cast; ring
  rw [hcard] at k
  exact k

end
end SlabHeat3D
