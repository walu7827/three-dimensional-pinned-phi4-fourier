import SlabHeat3D.M4GrSumSlab
import SlabHeat3D.M4GrSumY2

/-!
# M4: the first bound of le:gr-sum on the slab (factorial norm)

growing.tex, proof of le:gr-sum: "Take the real energy of each `Z_{i,l}`. […] the rise and
the descent are coefficient adjoints, and Lemma gr-identities gives
`nεRe⟨Z_{i,l},𝖱Z_{i-1,l}⟩=b_0Re⟨Z_{i-1,l},(T_ret)Z_{i-1,l}⟩` up to negligible errors […]
Weighting by `4^l`, the work entering from `l-1` is bounded by the first line of Lemma
gr-loc […] Hence `Y'≤C(1+(m+1)Y)`, which gives the first bound."

`slab_coarse_Y`: `gr_sum_first2` for the rescaled slab recursion `Ẑ_{i,l}=w_iZ_{i,l}`. The rise
work of one `(i,l)` is `b_0⟨Ẑ,GẐ⟩-w_i⟨nε𝖣^↓Z_{i+1,l}+b_0GZ_{i,l},Ẑ⟩` (`rise_scaled`), so with
`‖G‖≤γ` (any truncation of the return kernel, e.g. at `min(T,nr)`) and the descent error
`≤E` it is at most `(b_0γ+1/2)‖Ẑ‖²+w_m²E²/2`; the insertion bound `‖𝒫Z‖≤p‖Z‖+q`
(`ins_coarse`) becomes `‖𝒫Ẑ‖≤p‖Ẑ‖+w_mq`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem facW_mono {i i' : ℕ} (h : i ≤ i') : facW i ≤ facW i' :=
  Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le (by omega))

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- The rescaled slab recursion `w_iZ_{i,l}`. -/
theorem scRec_eq (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    (χ : ℝ → ℝ) (S0 : Ten J 4) (i l : ℕ) (r : ℝ) :
    recZ (E:=fun i => Ten J (2*i+4)) (fun i => (n:ℝ) • cSum (j:=2*i+4) (D)ᵀ-sc i • 1)
      (fun i => grP U H a τ z (2*i+4)) (fun i => (facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) b0
      (fun r => facW 0 • (χ r • S0)) i l r=scRec hν hε hs b0 H sc a τ z χ S0 i l r :=
  recZ_scale (E:=fun i => Ten J (2*i+4)) _ _ _ b0 _ facW (fun i => (facW_pos i).ne') i l r

/-- **le:gr-sum, first bound and last insertion, on the slab (factorial norm).** -/
theorem slab_coarse_Y (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) (χ : ℝ → ℝ) (hχ : Continuous χ) (S0 : Ten J 4) (m P : ℕ) {B c1 γ E p q : ℝ}
    (hb : 0 ≤ b0) (hsc : ∀ i,0 ≤ sc i) (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hc1 : 0 ≤ c1)
    (hsrc : ∀ r ∈ Icc 0 B,inner ℝ (scRec hν hε hs b0 H sc a τ z χ S0 0 0 r) (facW 0 • (χ r • S0)) ≤ c1)
    (hE : ∀ r ∈ Icc 0 B,∀ i < m,∀ l ≤ P,∃ G : Ten J (2*i+4) →L[ℝ] Ten J (2*i+4),(∀ v,‖G v‖ ≤ γ*‖v‖) ∧
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)+
        b0 • G (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ E)
    (hP : ∀ r ∈ Icc 0 B,∀ i ≤ m,∀ l < P,‖grP U H a τ z (2*i+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
      p*‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+q) :
    let a' := 2*c1+((m+1)*(P+1)*4^P)*(2*(facW m^2*E^2/2)+b0*(facW m*q)^2)
    let b' := 2*(b0*γ+1/2)+5*(b0*p)+b0+1
    (∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),∑ l ∈ range (P+1),(4:ℝ)^l*‖scRec hν hε hs b0 H sc a τ z χ S0 i l r‖^2 ≤
      a'/b'*(Real.exp (b'*r)-1)) ∧
    ∀ r ∈ Icc 0 B,∀ i ∈ range (m+1),‖scRec hν hε hs b0 H sc a τ z χ S0 i P r‖ ≤
      (2:ℝ)^(-(P:ℤ))*Real.sqrt (a'/b'*(Real.exp (b'*r)-1)) := by
  intro a' b'
  have hsrcc : Continuous fun r => facW 0 • (χ r • S0) := continuous_const.smul (hχ.smul continuous_const)
  have key := FiniteMin.gr_sum_first2 (E:=fun i => Ten J (2*i+4)) (fun i => (n:ℝ) • cSum (j:=2*i+4) (D)ᵀ-sc i • 1)
    (fun i => grP U H a τ z (2*i+4)) (fun i => (facW (i+1)/facW i) • (((n:ℝ)*ε) • riseL U⁻¹ (2*i+3))) b0 hsrcc
    (c1:=c1) (c2:=b0*γ+1/2) (η:=facW m^2*E^2/2) (p:=p) (q:=facW m*q) (B:=B) hb hp (by positivity) (by positivity) hc1 m P
    (fun i v => (levGen_dis hν hε hs hn (2*i+4) (Nat.cast_nonneg n) (sc i) v).trans
      (by have := hsc i; nlinarith [sq_nonneg ‖v‖]))
    (fun r hr => by rw [scRec_eq]; exact hsrc r hr)
    (fun r hr i hi l hl => by
      rw [scRec_eq,scRec_eq]
      obtain ⟨G,hG,hEl⟩ := hE r hr i hi l hl
      have h1 := rise_scaled_le U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
        (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r) ((n:ℝ)*ε) b0 G (facW_pos i) (facW_sq i)
        (by rw [show 2*i+3+3=2*(i+1)+4 by ring]; exact facW_sq (i+1)) hEl
      set x := facW i • recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r
      have hxs : scRec hν hε hs b0 H sc a τ z χ S0 i l r=x := rfl
      have h2 : inner ℝ x (G x) ≤ γ*‖x‖^2 := by
        have := real_inner_le_norm x (G x)
        have := hG x
        nlinarith [norm_nonneg x]
      have hw : facW i ≤ facW m := facW_mono hi.le
      have hE0 : 0 ≤ E := (norm_nonneg _).trans hEl
      have h3 : facW i*(E*‖x‖) ≤ ‖x‖^2/2+facW m^2*E^2/2 := by
        have := facW_pos i
        have h4 : facW i*E ≤ facW m*E := mul_le_mul_of_nonneg_right hw hE0
        nlinarith [sq_nonneg (‖x‖-facW i*E),norm_nonneg x,mul_nonneg (facW_pos i).le hE0]
      rw [hxs]
      have := mul_le_mul_of_nonneg_left h2 hb
      calc _ ≤ b0*inner ℝ x (G x)+facW i*(E*‖x‖) := h1
        _ ≤ _ := by nlinarith)
    (fun r hr i hi l hl => by
      rw [scRec_eq]
      have h := hP r hr i hi l hl
      have hw : facW i ≤ facW m := facW_mono hi
      simp only [scRec,map_smul,norm_smul,Real.norm_of_nonneg (facW_pos i).le]
      have := mul_le_mul_of_nonneg_left h (facW_pos i).le
      have : facW i*q ≤ facW m*q := mul_le_mul_of_nonneg_right hw hq
      nlinarith)
  simp only [scRec_eq] at key
  exact key

end

end SlabHeat3D
