import SlabHeat3D.M4DirSymRD
import SlabHeat3D.M4DirSnBd
import SlabHeat3D.M4PerGenNorm
import SlabHeat3D.M4DirFacePay

/-!
# M4, pr:dir-energy: the transport readout is bounded uniformly

directional.tex, proof of pr:dir-energy: the one-leg transport readout `τ\,\mathrm{RD}` of the weight is
a quantized symbol with bounded coefficients, so `‖\mathrm{RD}(t)‖\le K_R` uniformly in the slab and
in `t∈[0,T_0]`. This is used to change the weight `S_n` to `S_s` in its reading (`hX` of
`dir_level_combine`), at the cost `j^2(7/4)^{j-1}(κ/n)K_R‖Z‖^2`, which `n` pays.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum ProdBasis Set Tensor
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- `|∂_kω\,|\le1/ν`. -/
theorem nvel_abs {ν : ℝ} (hν : 0<ν) (k : SlabWave) : |nvel ν k| ≤ 1/ν := by
  unfold nvel
  have hf := frequency_ge hν k
  have hp : 0 < bareFrequency ν (0,k) := lt_of_lt_of_le hν hf
  rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp hν,one_mul]
  have : |(fourier 1 k.1).im| ≤ 1 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    simp
  nlinarith [abs_nonneg (fourier 1 k.1).im]

/-- `|Ω|\le\sqrt{ν^2+12}`. -/
theorem om_abs {ν : ℝ} (hν : 0<ν) (k : SlabWave) : |om ν k| ≤ Real.sqrt (ν^2+12) := by
  rw [abs_of_pos (lt_of_lt_of_le hν (frequency_ge hν k))]
  exact bareFrequency_le _

theorem aB_abs {ι : Type} {ν : ℝ} (hν : 0<ν) (S : Finset ι) {TE TO : ι → SlabWave → ℝ} {BT : ℝ}
    (hBT : ∀ i k,|TE i k| ≤ BT ∧ |TO i k| ≤ BT) (p : {i // i ∈ S} × Bool) (s : Bool) (k : SlabWave) :
    |aB ν S TE TO p s k| ≤ (ν^2+12+Real.sqrt (ν^2+12))*BT := by
  have hB : 0 ≤ BT := (abs_nonneg _).trans (hBT p.1.1 k).1
  have ho := om_abs hν k
  have hq : om ν k^2 ≤ ν^2+12 := by
    have := pow_le_pow_left₀ (abs_nonneg _) ho 2
    rwa [sq_abs,Real.sq_sqrt (by positivity)] at this
  have hs : |waveSign s| = 1 := by unfold waveSign; split_ifs <;> simp
  have h0 : 0 ≤ Real.sqrt (ν^2+12) := Real.sqrt_nonneg _
  unfold aB
  split_ifs
  · rw [abs_neg,abs_mul,abs_mul,hs,one_mul]
    have := mul_le_mul ho (hBT p.1.1 k).2 (abs_nonneg _) h0
    nlinarith [sq_nonneg (om ν k)]
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have := mul_le_mul hq (hBT p.1.1 k).1 (abs_nonneg _) (by positivity)
    nlinarith

/-- **The norm of a quantized symbol**, from `quantSymC_bil_le` and symmetry. -/
theorem quantSymC_norm {κ : Type} [Fintype κ] (g : κ → ℝ → ℝ) {G : ℝ} (hG : ∀ i,∀ x ∈ Icc (0:ℝ) 1,|g i x| ≤ G)
    (A : κ → Bool → SlabWave → ℝ) {b : ℝ} (hb : 0 ≤ b) (hA : ∀ i s k,|A i s k| ≤ b) :
    ‖quantSymC (n:=n) (M:=M) g A‖ ≤ (Fintype.card κ:ℝ)*((b/2)*(1+G^2)) :=
  sym_norm_le (quantSymC_tr g A) (by positivity) (quantSymC_bil_le g hG A hb hA)

variable {ι : Type}

/-- **The transport readout is bounded uniformly** in the slab and in `t∈[0,T_0]`. -/
theorem symRD_norm {ν : ℝ} (hν : 0<ν) (S : Finset ι) {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) {TE TO : ι → SlabWave → ℝ} {BT : ℝ}
    (hBT : ∀ i k,|TE i k| ≤ BT ∧ |TO i k| ≤ BT) :
    ∃ KR : ℝ,0 ≤ KR ∧ ∀ (n M : ℕ) [NeZero M] {fE fO : ι → ℤ → Face M → ℝ},
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
      ∀ t ∈ Icc 0 T0,‖symRD (n:=n) (M:=M) ν T1 S c d fE fO t‖ ≤ KR := by
  choose C1 hC1 hB1 using fun i => (piece_slice (hc i).1 T0).2
  choose C3 hC3 hB3 using fun i => (piece_slice (hc i).2 T0).2
  choose D1 hD1 hE1 using fun i => (cT_slice (hc i).1 T0).2
  choose D3 hD3 hE3 using fun i => (cT_slice (hc i).2 T0).2
  set G := ∑ i ∈ S,(C1 i+C3 i+D1 i+D3 i)
  have hle : ∀ i ∈ S,C1 i ≤ G ∧ C3 i ≤ G ∧ D1 i ≤ G ∧ D3 i ≤ G := by
    intro i hi
    have h := single_le_sum (f:=fun i => C1 i+C3 i+D1 i+D3 i) (fun j _ => by
      have := hC1 j; have := hC3 j; have := hD1 j; have := hD3 j; positivity) hi
    dsimp only at h
    have := hC1 i; have := hC3 i; have := hD1 i; have := hD3 i
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  set Bb := (ν^2+12+Real.sqrt (ν^2+12))*max BT 0
  have hBb : 0 ≤ Bb := by positivity
  have hA : ∀ p s k,|aB ν S TE TO p s k| ≤ Bb := fun p s k =>
    (aB_abs hν S hBT p s k).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  set cd := (Fintype.card ({i // i ∈ S} × Bool):ℝ)
  refine ⟨cd*((Bb/ν/2)*(1+G^2))+cd*((Bb/2)*(1+G^2)),by positivity,?_⟩
  intro n M _ fE fO hTE hTO t ht
  rw [symRD_quant ν T1 S c d hTE hTO t]
  refine (norm_sub_le _ _).trans (add_le_add (quantSymC_norm _ (G:=G) ?_ _ (b:=Bb/ν) (by positivity) ?_)
    (quantSymC_norm _ (G:=G) ?_ _ hBb hA))
  · intro p x _
    unfold gB
    split_ifs
    · simp only [one_mul]
      exact (clampF_bd (fun y hy => (hB3 p.1.1 t ht y hy).2.1) x).trans (hle p.1.1 p.1.2).2.1
    · simp only [one_mul]
      exact (clampF_bd (fun y hy => (hB1 p.1.1 t ht y hy).2.1) x).trans (hle p.1.1 p.1.2).1
  · intro p s k
    rw [abs_mul,abs_mul]
    have hs : |waveSign s| = 1 := by unfold waveSign; split_ifs <;> simp
    rw [hs,one_mul]
    have := mul_le_mul (nvel_abs hν k) (hA p s k) (abs_nonneg _) (by positivity)
    calc _ ≤ 1/ν*Bb := this
      _ = Bb/ν := by ring
  · intro p x _
    unfold gB
    split_ifs
    · simp only [one_mul]
      exact (clampF_bd (fun y hy => (hE3 p.1.1 t ht y hy).1) x).trans (hle p.1.1 p.1.2).2.2.2
    · simp only [one_mul]
      exact (clampF_bd (fun y hy => (hE1 p.1.1 t ht y hy).1) x).trans (hle p.1.1 p.1.2).2.2.1

/-- **`hX` of `dir_level_combine`**: with `‖S_n‖,‖S_s‖\le\frac74`, `‖S_n-S_s‖\le e` and `‖X‖\le K`,
`\sum_hW^{S_n}_h(X)\le\sum_hW^{S_s}_h(X)+j\,(j(7/4)^{j-1}eK‖Z‖^2)`. -/
theorem level_hX {j : ℕ} {Sn Ss X : Matrix J J ℝ} (h1 : ‖Sn‖ ≤ 7/4) (h2 : ‖Ss‖ ≤ 7/4) {e K : ℝ}
    (he : ‖Sn-Ss‖ ≤ e) (hK : ‖X‖ ≤ K) (Z : Ten J j) :
    ∑ h,wLeg Sn h X Z ≤ ∑ h,wLeg Ss h X Z+j*(j*(7/4:ℝ)^(j-1)*e*K*‖Z‖^2) := by
  have k := sum_wLeg_sub_norm (by norm_num) h1 h2 (by norm_num) X Z
  have : j*(7/4:ℝ)^(j-1)*‖Sn-Ss‖*‖X‖*‖Z‖^2 ≤ j*(7/4:ℝ)^(j-1)*e*K*‖Z‖^2 := by
    have e0 : 0 ≤ e := (norm_nonneg _).trans he
    gcongr
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  linarith

end
end SlabHeat3D
