import SlabHeat3D.GapFaceLink
import SlabHeat3D.GapFaceSpacing

/-! # M3, Lemma gap-face: the exact stiffness data

Paper (technical.tex): "restrict the two normal angles in the exact
stiffness basis to `[θ_*,π-θ_*]` … The spacings and face amplitudes of
Lemma gap-face then give `‖K_0^{-1}E‖≤C_{θ_*}N`."
Paper (Lemma gap-face): "`|√λ_j-√λ_l|≥ctm/N²` … with `c` depending only on
the constants of Lemma st-spec".

From Lemma st-spec, for each transverse mode: the normal eigenvectors of the
exact stiffness are orthonormal (distinct eigenvalues of a symmetric block),
they are eigenvectors of `R=√H` with frequencies `√λ`, the frequencies obey
the spacing of Lemma gap-face, the angles obey the upper bounds, and the face
amplitudes are `O(N^{-1/2})`. All constants are uniform in `M`.
-/

namespace SlabHeat3D.EulerSum
open MeasureTheory Set Filter Finset Matrix
open scoped Real Topology ComplexConjugate Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

section data
variable {n M : ℕ} [NeZero M]

/-- The real mode block of a translation invariant symmetric matrix is symmetric. -/
theorem realBlock_symm {A : Matrix (Site n M) (Site n M) ℝ} (hA : TranslInv A) (hs : Aᵀ=A) (k : Face M) :
    (Bonded.realBlock A k)ᵀ=Bonded.realBlock A k := by
  ext j l
  simp only [transpose_apply,Bonded.realBlock,modeBlock,Complex.re_sum,Complex.re_ofReal_mul]
  rw [← Equiv.sum_comp (Equiv.neg (Face M))]
  refine sum_congr rfl fun y _ => ?_
  have e1 : A (l,0) (j,-y)=A (j,0) (l,y) := by
    have := hA y (l,0) (j,-y)
    simp only [translSite_apply,zero_add,neg_add_cancel] at this
    rw [← this,← transpose_apply A (j,0) (l,y),hs]
  have e2 : (modeChar k (-y)).re=(modeChar k y).re := by
    rw [Bonded.modeChar_neg_conj,Complex.conj_re]
  simp only [Equiv.neg_apply,e1,e2]

/-- Eigenvectors of a symmetric matrix with distinct eigenvalues are orthogonal. -/
theorem eig_orth {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : Bᵀ=B) {u v : Fin m → ℝ} {a b : ℝ}
    (hu : B *ᵥ u=a • u) (hv : B *ᵥ v=b • v) (hab : a ≠ b) : ∑ i,u i*v i=0 := by
  have h1 : u ⬝ᵥ (B *ᵥ v)=b*(u ⬝ᵥ v) := by rw [hv,dotProduct_smul,smul_eq_mul]
  have h2 : u ⬝ᵥ (B *ᵥ v)=a*(u ⬝ᵥ v) := by
    rw [dotProduct_mulVec,← hB,vecMul_transpose,hu,smul_dotProduct,smul_eq_mul]
  have : (a-b)*(u ⬝ᵥ v)=0 := by rw [sub_mul]; linarith
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)

/-- The energy-coordinate root `R=√H` of the exact stiffness. -/
def energyRoot (n M : ℕ) [NeZero M] (ε : ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  cfc Real.sqrt (exactStiffness n M 1 1 ε)

theorem energyRoot_symm (ε : ℝ) : (energyRoot n M ε)ᵀ=energyRoot n M ε := cfc_symm _

/-- A normal eigenvector of the exact stiffness in the mode `k` is an
eigenvector of `R` with frequency `√λ`. -/
theorem root_mode_eigen {ε : ℝ} (he : 0 ≤ ε) {φ : Fin (n+1) → ℝ} {k : Face M} {lam : ℝ}
    (hφ : Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ=lam • φ) :
    complexStiffness (energyRoot n M ε) *ᵥ modeVec φ k=(Real.sqrt lam:ℂ) • modeVec φ k := by
  have sa : IsSelfAdjoint (exactStiffness n M 1 1 ε) := by
    rw [IsSelfAdjoint,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,exact_symm]
  refine cfc_eigen sa Real.sqrt ?_
  have hA := exactStiffness_translInv (n:=n) (M:=M) (ε:=ε) one_pos zero_le_one he
  have hi := Bonded.stiffness_inv (n:=n) (M:=M) (ε:=ε) one_pos zero_le_one he
  rw [mode_act hA hi,hφ]
  funext s
  simp only [modeVec,Pi.smul_apply,smul_eq_mul]
  push_cast; ring

/-! ### The data at `k` and `-k`

The real mode block and the mode function `h_k` are the same at `k` and `-k`,
so the eigen data can be chosen equal there; then `E` maps real coefficients
to real ones. -/

theorem modeChar_negk (k y : Face M) : modeChar (-k) y=starRingEnd ℂ (modeChar k y) := by
  rw [modeChar_comm (-k),Bonded.modeChar_neg_conj,modeChar_comm]

theorem realBlock_neg (A : Matrix (Site n M) (Site n M) ℝ) (k : Face M) :
    Bonded.realBlock A (-k)=Bonded.realBlock A k := by
  ext l j
  simp only [Bonded.realBlock,modeBlock,modeChar_negk]
  have e : ∑ y,(A (l,0) (j,y):ℂ)*starRingEnd ℂ (modeChar k y)=
      starRingEnd ℂ (∑ y,(A (l,0) (j,y):ℂ)*modeChar k y) := by
    rw [map_sum]; simp only [map_mul,Complex.conj_ofReal]
  rw [e,Complex.conj_re]

theorem cos_val_neg (a : ZMod M) :
    Real.cos (2*Real.pi*((-a).val:ℝ)/M)=Real.cos (2*Real.pi*(a.val:ℝ)/M) := by
  have h1 := stdAddChar_cos a
  have h2 := stdAddChar_cos (-a)
  rw [neg_neg,add_comm,h1] at h2
  have := Complex.ofReal_injective h2
  linarith

theorem modeA_neg (k : Face M) : modeA (-k)=modeA k := by
  simp only [modeA,transEig,Prod.fst_neg,Prod.snd_neg,cos_val_neg]

theorem modeKernel_neg (ν g ε : ℝ) (k : Face M) :
    Bonded.modeKernel M ν g ε (-k)=Bonded.modeKernel M ν g ε k := by
  funext m
  simp only [Bonded.modeKernel,modeChar_negk]
  have e : ∑ b,(Bonded.famLim (Bonded.n3StiffFam M ν g ε) m 0 0 b:ℂ)*starRingEnd ℂ (modeChar k b)=
      starRingEnd ℂ (∑ b,(Bonded.famLim (Bonded.n3StiffFam M ν g ε) m 0 0 b:ℂ)*modeChar k b) := by
    rw [map_sum]; simp only [map_mul,Complex.conj_ofReal]
  rw [e,Complex.conj_re]

theorem hMode_neg (ε : ℝ) (k : Face M) : Bonded.hMode M ε (-k)=Bonded.hMode M ε k := by
  funext x
  simp only [Bonded.hMode,modeA_neg,modeKernel_neg]

end data

/-- **The exact stiffness data for Lemma gap-face** (Lemma st-spec), with
constants uniform in `M`: orthonormal normal eigenvectors `φ`, angles `θ`,
the eigen relations for `H` and `R=√H`, the spacing of the frequencies, the
angle bounds and the face amplitudes. -/
theorem gap_face_data : ∃ ε0,0<ε0 ∧ ∃ A0 c A : ℝ,0<c ∧ ∀ (M : ℕ) [NeZero M] {ε : ℝ},0<ε → ε ≤ ε0 →
    ∀ n : ℕ,A0 ≤ ε*((n+1:ℕ):ℝ) →
    ∃ φ : Face M → Fin (n+1) → Fin (n+1) → ℝ,∃ θ : Face M → Fin (n+1) → ℝ,
      (∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) ∧
      (∀ k j,θ k j ∈ Set.Icc 0 π) ∧
      (∀ k j,Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ k j=
        Bonded.hMode M ε k (-2*Real.cos (θ k j)) • φ k j) ∧
      (∀ α : Face M × Fin (n+1),complexStiffness (energyRoot n M ε) *ᵥ modeVec (φ α.1 α.2) α.1=
        (Real.sqrt (Bonded.hMode M ε α.1 (-2*Real.cos (θ α.1 α.2))):ℂ) • modeVec (φ α.1 α.2) α.1) ∧
      (∀ k (j l : Fin (n+1)),c*(|((j:ℕ):ℝ)-(l:ℕ)| *min (((j:ℕ):ℝ)+(l:ℕ)+2) (2*((n+1:ℕ):ℝ)-(j:ℕ)-(l:ℕ)))/
        ((n+1:ℕ):ℝ)^2 ≤ |Real.sqrt (Bonded.hMode M ε k (-2*Real.cos (θ k j)))-
          Real.sqrt (Bonded.hMode M ε k (-2*Real.cos (θ k l)))|) ∧
      (∀ k (j : Fin (n+1)),θ k j ≤ (((j:ℕ):ℝ)+1)*π/((n+1:ℕ):ℝ)) ∧
      (∀ k (j : Fin (n+1)),π-θ k j ≤ 2*(((n+1:ℕ):ℝ)-(j:ℕ))*π/((n+1:ℕ):ℝ)) ∧
      (∀ k j,φ k j 0^2+φ k j (Fin.last n)^2 ≤ A^2/((n+1:ℕ):ℝ)) ∧
      (∀ k,φ (-k)=φ k) ∧ (∀ k,θ (-k)=θ k) := by
  obtain ⟨ε0,ε00,A0,a,Camp,a0,hs⟩ := Bonded.st_spec_mode_unif
  have pp := Real.pi_pos
  refine ⟨ε0,ε00,A0,1/2*a^2/(π^2*Real.sqrt 14),2*Camp,by positivity,fun M _ {ε} hε hε0 n hA => ?_⟩
  choose θ0 ψ0 hP0 using fun k : Face M => hs M hε hε0 n k hA
  -- one representative of `{k,-k}`
  let e := Fintype.equivFin (Face M)
  let rep : Face M → Face M := fun k => if e k ≤ e (-k) then k else -k
  have rep_neg (k : Face M) : rep (-k)=rep k := by
    simp only [rep,neg_neg]
    by_cases h1 : e k ≤ e (-k)
    · by_cases h2 : e (-k) ≤ e k
      · have : k=-k := e.injective (le_antisymm h1 h2)
        rw [if_pos h2,if_pos h1]; exact this.symm
      · rw [if_neg h2,if_pos h1]
    · rw [if_pos (le_of_lt (not_le.mp h1)),if_neg h1]
  have rep_or (k : Face M) : rep k=k ∨ rep k=-k := by
    simp only [rep]; split_ifs <;> simp
  have hRB (k : Face M) : Bonded.realBlock (exactStiffness n M 1 1 ε) (rep k)=
      Bonded.realBlock (exactStiffness n M 1 1 ε) k := by
    rcases rep_or k with h|h <;> rw [h]; exact realBlock_neg _ k
  have hHM (k : Face M) : Bonded.hMode M ε (rep k)=Bonded.hMode M ε k := by
    rcases rep_or k with h|h <;> rw [h]; exact hMode_neg ε k
  have hP (k : Face M) := hP0 (rep k)
  simp only [hRB,hHM] at hP
  change ∀ k,_ at hP
  have N0 : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  refine ⟨fun k j => ψ0 (rep k) j,fun k j => θ0 (rep k) j,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · -- orthonormal
    intro k j l
    obtain ⟨hθ,hsp,hψ,hh,hr,-⟩ := hP k
    by_cases hjl : j=l
    · subst hjl; rw [if_pos rfl,← (hψ j j.2).1]; exact sum_congr rfl fun i _ => (sq _).symm
    · rw [if_neg hjl]
      have sym := realBlock_symm (exactStiffness_translInv (n:=n) (M:=M) (ε:=ε) one_pos zero_le_one hε.le)
        (exact_symm 1 1 ε) k
      refine eig_orth sym (hψ j j.2).2.1 (hψ l l.2).2.1 fun e => hjl ?_
      have hx : -2*Real.cos (θ0 (rep k) j)=-2*Real.cos (θ0 (rep k) l) := by
        have := hh (-2*Real.cos (θ0 (rep k) j)) (-2*Real.cos (θ0 (rep k) l))
        rw [e,sub_self,abs_zero] at this
        have := abs_nonneg (-2*Real.cos (θ0 (rep k) j)- -2*Real.cos (θ0 (rep k) l))
        have : |(-2*Real.cos (θ0 (rep k) j))- -2*Real.cos (θ0 (rep k) l)|=0 := by linarith
        linarith [abs_eq_zero.mp this]
      have hc : Real.cos (θ0 (rep k) j)=Real.cos (θ0 (rep k) l) := by linarith
      have tj := (hθ j j.2).1; have tl := (hθ l l.2).1
      have ht : θ0 (rep k) j=θ0 (rep k) l := Real.injOn_cos ⟨tj.1.le,tj.2.le⟩ ⟨tl.1.le,tl.2.le⟩ hc
      have := hsp j j.2 l l.2
      rw [ht,sub_self,abs_zero] at this
      have h0 : |((j:ℕ):ℝ)-(l:ℕ)|=0 := by
        have := abs_nonneg (((j:ℕ):ℝ)-(l:ℕ))
        have : a*|((j:ℕ):ℝ)-(l:ℕ)| ≤ 0 := by
          rwa [div_le_iff₀ N0,zero_mul] at *
        nlinarith
      have : ((j:ℕ):ℝ)=(l:ℕ) := by linarith [abs_eq_zero.mp h0]
      exact Fin.ext (by exact_mod_cast this)
  · intro k j
    obtain ⟨hθ,-⟩ := hP k
    exact ⟨(hθ j j.2).1.1.le,(hθ j j.2).1.2.le⟩
  · intro k j
    exact ((hP k).2.2.1 j j.2).2.1
  · intro α
    exact root_mode_eigen hε.le ((hP α.1).2.2.1 α.2 α.2.2).2.1
  · intro k j l
    obtain ⟨hθ,hsp,hψ,hh,hr,-⟩ := hP k
    have := gap_face_sqrt_spacing (N:=n+1) (Nat.succ_pos n) (θ:=θ0 (rep k))
      (lam:=fun j => Bonded.hMode M ε k (-2*Real.cos (θ0 (rep k) j))) (h:=Bonded.hMode M ε k)
      (a:=a) (κ:=1/2) (Λ:=14) a0 (by norm_num) (by norm_num)
      (fun j hj => (hθ j hj).1.1.le) (fun j hj => (hθ j hj).1.2.le)
      (fun j hj => (hθ j hj).2.1) (fun j hj => (hθ j hj).2.2.1) hsp
      (fun x y => hh x y) (fun j _ => rfl) (fun j hj => by linarith [(hr j hj).1]) (fun j hj => (hr j hj).2)
      j.2 l.2
    simpa using this
  · intro k j
    exact ((hP k).1 j j.2).2.2.2.1
  · intro k j
    exact ((hP k).1 j j.2).2.2.2.2
  · intro k j
    obtain ⟨hθ,-,hψ,-⟩ := hP k
    have face (i : Fin (n+1)) (hi : min (i:ℕ) (n+1-1-(i:ℕ))=0) : ψ0 (rep k) j i^2 ≤ Camp^2/((n+1:ℕ):ℝ) := by
      have b := (hψ j j.2).2.2 i
      rw [hi] at b
      have d0 := Bonded.dWeight_nonneg hε (hθ j j.2).1
      have d1 : dWeight ε (θ0 (rep k) j) ≤ 1 := min_le_left _ _
      have s0 : 0<Real.sqrt ((n+1:ℕ):ℝ) := Real.sqrt_pos.mpr N0
      have b' : |ψ0 (rep k) j i| ≤ Camp*dWeight ε (θ0 (rep k) j)/Real.sqrt ((n+1:ℕ):ℝ) := by simpa using b
      have : ψ0 (rep k) j i^2 ≤ (Camp*dWeight ε (θ0 (rep k) j)/Real.sqrt ((n+1:ℕ):ℝ))^2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) b' 2
        rwa [sq_abs] at this
      refine this.trans ?_
      rw [div_pow,Real.sq_sqrt N0.le,mul_pow]
      gcongr
      calc Camp^2*dWeight ε (θ0 (rep k) j)^2 ≤ Camp^2*1 := by
            gcongr; nlinarith
        _ = Camp^2 := mul_one _
    have f0 := face 0 (by simp)
    have fl := face (Fin.last n) (by simp)
    calc ψ0 (rep k) j 0^2+ψ0 (rep k) j (Fin.last n)^2 ≤ Camp^2/((n+1:ℕ):ℝ)+Camp^2/((n+1:ℕ):ℝ) := add_le_add f0 fl
      _ ≤ (2*Camp)^2/((n+1:ℕ):ℝ) := by
          rw [← add_div]; gcongr; nlinarith [sq_nonneg Camp]
  · intro k; simp only [rep_neg]
  · intro k; simp only [rep_neg]

end
end SlabHeat3D.EulerSum
