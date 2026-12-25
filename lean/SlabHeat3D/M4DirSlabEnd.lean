import SlabHeat3D.M4DirEndFace
import SlabHeat3D.M4DirEndP1

/-!
# M4, pr:dir-energy: the endpoint comparison on the slab

"Compare the endpoints leg by leg. If `P` applies `S(0)` on any subset of the other legs, (P1) on
`P^{1/2}Z` gives `⟨PS_h(0)⟩_Z\ge(1+\xi_0/2)⟨P⟩_Z-\eta_*`; the boundary correction `H_b` costs only additive face
terms. Similarly at `T_0`. Iterating `j` times costs `C^j\eta_*`."

The single-leg endpoint inequalities (`end_weight_lower`, `end_weight_upper`), the depth reading of
le:dir-face, third line (`dir_face_third`, read by `depth_eta`), and the iteration with its error readings
(`end_lower_eta`, `end_upper_eta`), with one choice of the constants:

* `slab_end_lower`: at remaining time `0`, `N^{S(0)}\ge q^j‖Z‖^2-jq^j\eta`, `q=1+\kappa\tau-\zeta-\tau K_0(1/n+\varepsilon+\delta)`;
* `slab_end_upper`: at remaining time `T_0`, `N^{S(T_0)}\le q^j‖Z‖^2+j\eta`, `q=1-\kappa\tau+\zeta+\tau K_0(\dots)+\tau e_E`,
  where `y^TEy\le e_E|y|^2` bounds the added symbol `E=\delta_b(B^h)^TB^h` of eq:dir-S.

Here `\eta=(3/2)^{j-1}c_\eta(‖Z‖‖\mathsf C_jZ‖+‖\mathsf C_jZ‖^2)`, with `c_\eta` fixed by the face band, the face weight and
`H_b`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped Matrix.Norms.L2Operator

/-- **The endpoint at remaining time `0` on the slab.** -/
theorem slab_end_lower {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) {ι : Type} (S : Finset ι)
    {TE TO : ι → C(SlabWave,ℝ)} (hT : ∀ i,(∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) (hT0 : 0 ≤ T0) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    (A : ℝ) (R0 : ℕ) {τ κ : ℝ} (hτ : 0 ≤ τ) (hb0 : ∀ x,0 ≤ x → x ≤ 1 → ∀ k,κ ≤ b 0 x k)
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ σ K0 Kf Cf η₀ : ℝ,0<σ ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧ 0 ≤ Cf ∧ 0<η₀ ∧ ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
    ∀ {δ : ℝ},0<δ → ∀ n ≥ N,∀ (M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R0+1)<n+1 →
    2 ≤ n → ∀ c0 : ℝ,(∀ i,|3*ε*(hartreeProfile n M p zero_le_one hε hs i-c0)| ≤ η₀) →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
    ∀ (Cn : ℝ) (Hb E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),(∀ y,0 ≤ bil E y y) →
    ∀ {KH : ℝ} {L : ℕ},0 ≤ KH →
    (∀ y,|bil Hb y y| ≤ KH*∑ l ∈ range L,faceMom (hartreeEnergyRoot n M p zero_le_one hε hs) y l^2) →
    ∀ {β : ℝ},0 ≤ β → ‖(energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ‖ ≤ β →
    ((1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO 0-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO 0-Cn • Hb+E))ᵀ)).PosSemidef →
    ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-
      (1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO 0-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO 0-Cn • Hb+E))ᵀ)).PosSemidef →
    1 ≤ 1+κ*τ-ζ-τ*(K0*(1/n+ε+δ)) →
    ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
    (1+κ*τ-ζ-τ*(K0*(1/n+ε+δ)))^j*‖Z‖^2-j*(1+κ*τ-ζ-τ*(K0*(1/n+ε+δ)))^j*((3/2:ℝ)^(j-1)*
      (((C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+(|τ*Cn| *KH)*∑ l ∈ range L,β^(2*l))*
        (‖Z‖*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ Z‖+
          ‖cSum (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ Z‖^2))) ≤
      inner ℝ (prodOp (fun _ => (1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO 0-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO 0-Cn • Hb+E))ᵀ)) Z) Z := by
  obtain ⟨σ,K0,Kf,hσ,hK0,hKf,R,N,C,hC,hw⟩ := end_weight_lower p he0 he00 S hT T0 hT0 hc hbe A R0 hτ
    (fun x h0 h1 k => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hb0 x h0 h1 k) hτ) hζ
  obtain ⟨b',hb',η₀,hη₀,Cf,hCf,hF⟩ := dir_face_third p (half_pos hσ)
  refine ⟨σ,K0,Kf,Cf,η₀,hσ,hK0,hKf,hCf,hη₀,R,N,C,hC,?_⟩
  intro δ hδ n hn M _ ε hε hs heε hR h2 c0 hprof fE fO hf hfE hfO Cn Hb E hE KH L hKH hH β hβ hB hS hSc hq1 j Z
  have hu := energy_root_symm (n:=n) (M:=M) p hε hs
  have hn0 : 0<n := by omega
  exact end_lower_eta hn0 hu hβ hB hS hSc hH hC (c':=τ*(Kf*(1+1/δ))) (by positivity) hσ.le hKH R Z
    (fun r => depth_eta hn0 hu hb'.le hCf r Z (hF n M hε hs c0 h2 hprof r Z)) hq1
    (fun y => hw hδ n hn M ε hε hs heε hR hf hfE hfO Cn Hb E hE y) hCf

/-- **The endpoint at remaining time `T_0` on the slab.** -/
theorem slab_end_upper {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) {ι : Type} (S : Finset ι)
    {TE TO : ι → C(SlabWave,ℝ)} (hT : ∀ i,(∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) (hT0 : 0 ≤ T0) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    (A : ℝ) (R0 : ℕ) {τ κ : ℝ} (hτ : 0 ≤ τ) (hbT : ∀ x,0 ≤ x → x ≤ 1 → ∀ k,b T0 x k ≤ -κ)
    {ζ : ℝ} (hζ : 0<ζ) :
    ∃ σ K0 Kf Cf η₀ : ℝ,0<σ ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧ 0 ≤ Cf ∧ 0<η₀ ∧ ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
    ∀ {δ : ℝ},0<δ → ∀ n ≥ N,∀ (M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R0+1)<n+1 →
    2 ≤ n → ∀ c0 : ℝ,(∀ i,|3*ε*(hartreeProfile n M p zero_le_one hε hs i-c0)| ≤ η₀) →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
    ∀ (Cn : ℝ) (Hb E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {eE : ℝ},
    (∀ y,bil E y y ≤ eE*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y) →
    ∀ {KH : ℝ} {L : ℕ},0 ≤ KH →
    (∀ y,|bil Hb y y| ≤ KH*∑ l ∈ range L,faceMom (hartreeEnergyRoot n M p zero_le_one hε hs) y l^2) →
    ∀ {β : ℝ},0 ≤ β → ‖(energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ‖ ≤ β →
    ((1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO T0-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO T0-Cn • Hb+E))ᵀ)).PosSemidef →
    ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-
      (1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO T0-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO T0-Cn • Hb+E))ᵀ)).PosSemidef →
    0 ≤ 1-κ*τ+ζ+τ*(K0*(1/n+ε+δ))+τ*eE → 1-κ*τ+ζ+τ*(K0*(1/n+ε+δ))+τ*eE ≤ 1 →
    ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
    inner ℝ (prodOp (fun _ => (1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO T0-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M p zero_le_one hε hs) ν S c d fE fO T0-Cn • Hb+E))ᵀ)) Z) Z ≤
      (1-κ*τ+ζ+τ*(K0*(1/n+ε+δ))+τ*eE)^j*‖Z‖^2+j*((3/2:ℝ)^(j-1)*
      (((C*Real.exp (σ*R)+τ*(Kf*(1+1/δ)))*Cf+(|-(τ*Cn)| *KH)*∑ l ∈ range L,β^(2*l))*
        (‖Z‖*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ Z‖+
          ‖cSum (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ Z‖^2))) := by
  obtain ⟨σ,K0,Kf,hσ,hK0,hKf,R,N,C,hC,hw⟩ := end_weight_upper p he0 he00 S hT T0 hT0 hc hbe A R0 hτ
    (fun x h0 h1 k => by have := mul_le_mul_of_nonneg_left (hbT x h0 h1 k) hτ; linarith) hζ
  obtain ⟨b',hb',η₀,hη₀,Cf,hCf,hF⟩ := dir_face_third p (half_pos hσ)
  refine ⟨σ,K0,Kf,Cf,η₀,hσ,hK0,hKf,hCf,hη₀,R,N,C,hC,?_⟩
  intro δ hδ n hn M _ ε hε hs heε hR h2 c0 hprof fE fO hf hfE hfO Cn Hb E eE hE KH L hKH hH β hβ hB hS hSc hq0 hq1 j Z
  have hu := energy_root_symm (n:=n) (M:=M) p hε hs
  have hn0 : 0<n := by omega
  refine end_upper_eta hn0 hu hβ hB hS hSc hH hC (c':=τ*(Kf*(1+1/δ))) (by positivity) hσ.le hKH R Z
    (fun r => depth_eta hn0 hu hb'.le hCf r Z (hF n M hε hs c0 h2 hprof r Z)) hq0 hq1 (fun y => ?_) hCf
  have h1 := hw hδ n hn M ε hε hs heε hR hf hfE hfO Cn Hb E y
  have h2 := mul_le_mul_of_nonneg_left (hE y) hτ
  simp only [bil_add,bil_smul] at h1 ⊢
  nlinarith [h1,h2]

end SlabHeat3D
