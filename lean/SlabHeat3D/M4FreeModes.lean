import SlabHeat3D.M4CosBasis
import SlabHeat3D.M4GrLayerFree
import SlabHeat3D.InnerBand
import SlabHeat3D.GapFaceLink
import SlabHeat3D.ReflectedConvolution

/-!
# M4: the free-end modes of the bare stiffness

growing.tex, le:gr-layer, third bound: "Decompose `C_j^0` into free-end cosines,
transverse Fourier modes and polarizations." On the open slab with free ends the
bare stiffness `K_0=ν²+Δ_free` has the eigenvectors
`v_{h,k}(l,x)=φ_h(l)w_k(x)/M` (`φ_h` the normalized free-end cosines, `w_k` the
transverse characters) with eigenvalues `ν²+τ_k+2-2\cos θ_h` (`K0_mode`), and
`U_0=√K_0` has eigenvalues their square roots (`root_mode`). The `v_{h,k}` are
orthonormal (`siteMode_orth`).
-/

namespace SlabHeat3D.EulerSum
open Matrix Finset
open scoped ComplexConjugate MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- The bare free-end stiffness `K_0`. -/
def bareK (n M : ℕ) [NeZero M] (ν : ℝ) : Matrix (Site n M) (Site n M) ℝ := hartreeMatrix ν 1 0 (0 : Field n M)

theorem bareK_symm (ν : ℝ) : (bareK n M ν)ᵀ=bareK n M ν := by
  simp [bareK,hartreeMatrix,Matrix.transpose_add,Matrix.transpose_mul]

/-- The normal mode vector. -/
def cosV (n : ℕ) (h : Fin (n+1)) : Fin (n+1) → ℝ := fun l => CosBasis.cosB (n+1) h l

/-- The eigenvalue `ν²+τ_k+2-2\cos θ_h`. -/
def bareEig (n : ℕ) (ν : ℝ) (h : Fin (n+1)) (k : Face M) : ℝ :=
  ν^2+transEig k+2-2*Real.cos (CosBasis.ang (n+1) h)

/-- The site mode `v_{h,k}(l,x)=φ_h(l)w_k(x)/M`. -/
def siteMode (h : Fin (n+1)) (k : Face M) : Site n M → ℂ :=
  fun s => (CosBasis.cosB (n+1) h s.1:ℂ)*modeChar k s.2/(M:ℂ)

theorem modeMat_cos (ν : ℝ) (k : Face M) (h : Fin (n+1)) :
    modeMat n ν 1 k *ᵥ cosV n h=bareEig n ν h k • cosV n h := by
  have hP := path_cos_eigen (N:=n+1) (θ:=CosBasis.ang (n+1) h) (k:=(h:ℕ))
    (by simp only [CosBasis.ang]; push_cast; field_simp)
  have e : cosV n h=CosBasis.nrm (n+1) h • (fun j : Fin (n+1) => Real.cos ((((j:ℕ):ℝ)+1/2)*CosBasis.ang (n+1) h)) := by
    funext j; simp [cosV,CosBasis.cosB]
  rw [e,mulVec_smul,modeMat,add_mulVec,smul_mulVec,one_mulVec,one_smul,hP,smul_comm _ (CosBasis.nrm (n+1) h)]
  funext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bareEig]
  ring

theorem modeMat_symm (ν : ℝ) (k : Face M) : (modeMat n ν 1 k)ᵀ=modeMat n ν 1 k := by
  unfold modeMat
  rw [transpose_add,transpose_smul,transpose_smul,transpose_one]
  congr 2
  ext i j
  simp only [transpose_apply,pathMatrix]
  have : ((i:ℕ)=j ∧ (i:ℕ)=0)=((j:ℕ)=i ∧ (j:ℕ)=0) := by
    apply propext; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1.symm,by omega⟩
  have h2 : ((i:ℕ)=j ∧ (i:ℕ)+1=n+1)=((j:ℕ)=i ∧ (j:ℕ)+1=n+1) := by
    apply propext; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1.symm,by omega⟩
  simp only [this,h2]; ring

/-- `∑_xw_k(x)K_0((l,x),t)=(modeMat_k)_{l,t_1}w_k(t_2)`. -/
theorem bareK_layer (ν : ℝ) (k : Face M) (l : Fin (n+1)) (t : I) :
    ∑ x : Face M,modeChar k x*(bareK n M ν (l,x) t:ℂ)=(modeMat n ν 1 k l t.1:ℂ)*modeChar k t.2 := by
  have h := mode_layer_action (n:=n) ν 1 k (Pi.single t 1) l
  have e1 : complexLayerPair (modeChar k) (hartreeMatrix ν 1 0 (0 : Field n M) *ᵥ Pi.single t 1) l=
      ∑ x : Face M,modeChar k x*(bareK n M ν (l,x) t:ℂ) := by
    unfold complexLayerPair bareK
    refine sum_congr rfl fun x _ => ?_
    rw [mulVec_single_one]; rfl
  have e2 : ∀ j,complexLayerPair (modeChar k) (Pi.single t (1:ℝ)) j=if j=t.1 then modeChar k t.2 else 0 := by
    intro j
    unfold complexLayerPair
    by_cases hj : j=t.1
    · rw [if_pos hj,sum_eq_single t.2]
      · rw [show ((j,t.2):Site n M)=t by rw [hj]]; simp
      · intro x _ hx
        rw [Pi.single_eq_of_ne (by intro e; exact hx (congrArg Prod.snd e))]; simp
      · simp
    · rw [if_neg hj]
      refine sum_eq_zero fun x _ => ?_
      rw [Pi.single_eq_of_ne (by intro e; exact hj (congrArg Prod.fst e))]; simp
  rw [e1] at h
  rw [h]
  simp only [e2,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]

/-- **`K_0v_{h,k}=λ_{h,k}v_{h,k}`.** -/
theorem K0_mode (ν : ℝ) (h : Fin (n+1)) (k : Face M) (s : I) :
    ∑ t,(bareK n M ν s t:ℂ)*siteMode h k t=(bareEig n ν h k:ℂ)*siteMode h k s := by
  have hs : ∀ t,bareK n M ν s t=bareK n M ν t s := fun t => by
    rw [← transpose_apply (bareK n M ν) t s,bareK_symm]
  simp only [hs,siteMode]
  rw [Fintype.sum_prod_type]
  have hl : ∀ l : Fin (n+1),∑ x : Face M,(bareK n M ν (l,x) s:ℂ)*((CosBasis.cosB (n+1) h (l,x).1:ℂ)*modeChar k (l,x).2/(M:ℂ))=
      (CosBasis.cosB (n+1) h l:ℂ)/(M:ℂ)*((modeMat n ν 1 k l s.1:ℂ)*modeChar k s.2) := by
    intro l
    rw [← bareK_layer ν k l s,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [sum_congr rfl fun l _ => hl l]
  have hm := congrFun (modeMat_cos (n:=n) ν k h) s.1
  have hsym : ∀ l,modeMat n ν 1 k l s.1=modeMat n ν 1 k s.1 l := fun l => by
    rw [← transpose_apply (modeMat n ν 1 k) s.1 l,modeMat_symm]
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,cosV] at hm
  have hmC : ∑ l : Fin (n+1),(modeMat n ν 1 k s.1 l:ℂ)*(CosBasis.cosB (n+1) h l:ℂ)=
      (bareEig n ν h k:ℂ)*(CosBasis.cosB (n+1) h s.1:ℂ) := by exact_mod_cast hm
  calc ∑ l : Fin (n+1),(CosBasis.cosB (n+1) h l:ℂ)/(M:ℂ)*((modeMat n ν 1 k l s.1:ℂ)*modeChar k s.2)
      = (∑ l : Fin (n+1),(modeMat n ν 1 k s.1 l:ℂ)*(CosBasis.cosB (n+1) h l:ℂ))*modeChar k s.2/(M:ℂ) := by
        rw [sum_mul,sum_div]
        exact sum_congr rfl fun l _ => by rw [hsym]; ring
    _ = _ := by rw [hmC]; ring

theorem modeChar_norm (k x : Face M) : ‖modeChar k x‖=1 := by
  simp only [modeChar,norm_mul,AddChar.norm_apply,mul_one]

theorem modeChar_conj_mul (k x : Face M) : conj (modeChar k x)*modeChar k x=1 := by
  rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,modeChar_norm]; simp

/-- **Orthonormality of the site modes.** -/
theorem siteMode_orth (h h' : Fin (n+1)) (k k' : Face M) :
    ∑ s,conj (siteMode h k s)*siteMode h' k' s=if (h,k)=(h',k') then 1 else 0 := by
  have hM : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hc := char_orth (M:=M) k k'
  have hcos := CosBasis.cosB_orth (N:=n+1) h.isLt h'.isLt
  simp only [siteMode,map_div₀,map_mul,Complex.conj_ofReal,map_natCast]
  rw [Fintype.sum_prod_type]
  have e : ∀ l : Fin (n+1),∑ x : Face M,(CosBasis.cosB (n+1) h l:ℂ)*conj (modeChar k x)/(M:ℂ)*
      ((CosBasis.cosB (n+1) h' l:ℂ)*modeChar k' x/(M:ℂ))=
      (CosBasis.cosB (n+1) h l:ℂ)*(CosBasis.cosB (n+1) h' l:ℂ)/(M:ℂ)^2*(if k'=k then (M:ℂ)^2 else 0) := by
    intro l
    rw [← hc,mul_sum]
    exact sum_congr rfl fun x _ => by rw [show star (modeChar k x)=conj (modeChar k x) from rfl]; field_simp
  simp only [e]
  rw [← sum_mul,← sum_div]
  have hcos' : ∑ l : Fin (n+1),(CosBasis.cosB (n+1) h l:ℂ)*(CosBasis.cosB (n+1) h' l:ℂ)=
      if (h:ℕ)=h' then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => CosBasis.cosB (n+1) h l*CosBasis.cosB (n+1) h' l)] at hcos
    have := congrArg (fun r : ℝ => (r:ℂ)) hcos
    push_cast at this; rw [this]; split_ifs <;> simp
  rw [hcos']
  by_cases e1 : h=h' <;> by_cases e2 : k=k'
  · subst e1; subst e2; simp [hM]
  · simp [e2,Ne.symm e2]
  · simp [Fin.val_inj,e1]
  · simp [Fin.val_inj,e1]

/-- **Layer mass of a site mode**: `∑_x|v_{h,k}(l,x)|²=φ_h(l)²≤2/(n+1)`. -/
theorem siteMode_layer (h : Fin (n+1)) (k : Face M) (l : Fin (n+1)) :
    ∑ x : Face M,‖siteMode h k (l,x)‖^2 ≤ 2/((n:ℝ)+1) := by
  have hM : (0:ℝ)<M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have e : ∀ x : Face M,‖siteMode h k (l,x)‖^2=CosBasis.cosB (n+1) h l^2/(M:ℝ)^2 := by
    intro x
    simp only [siteMode,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,modeChar_norm,mul_one,
      Complex.norm_natCast]
    rw [div_pow,sq_abs]
  simp only [e,sum_const,card_univ,nsmul_eq_mul]
  have hc : Fintype.card (Face M)=M^2 := by simp [sq]
  rw [hc]
  push_cast
  rw [mul_div_assoc',mul_div_cancel_left₀ _ (by positivity)]
  have := CosBasis.cosB_sq_le (N:=n+1) (by omega) h l
  push_cast at this; exact this

theorem freeRoot_cfc (hν : 0<ν) : freeRoot n M hν=cfc Real.sqrt (bareK n M ν) := by
  unfold freeRoot hartreeEnergyRoot
  have hK : physicalHartree n M hν zero_le_one le_rfl (zero_stiff hν)=bareK n M ν := by
    unfold physicalHartree bareK hartreeMatrix; simp
  rw [CFC.sqrt_eq_real_sqrt _ (physical_Hartree_posDef hν zero_le_one le_rfl (zero_stiff hν)).posSemidef.nonneg,
    cfcₙ_eq_cfc (hf0:=Real.sqrt_zero),hK]

/-- **`U_0v_{h,k}=√λ_{h,k}v_{h,k}`.** -/
theorem root_mode (hν : 0<ν) (h : Fin (n+1)) (k : Face M) (s : I) :
    ∑ t,(freeRoot n M hν s t:ℂ)*siteMode h k t=(Real.sqrt (bareEig n ν h k):ℂ)*siteMode h k s := by
  have sa : IsSelfAdjoint (bareK n M ν) := by
    rw [IsSelfAdjoint,Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,bareK_symm]
  have hv : complexStiffness (bareK n M ν) *ᵥ siteMode h k=(bareEig n ν h k:ℂ) • siteMode h k := by
    funext s; simp only [mulVec,dotProduct,complexStiffness,map_apply,Complex.ofRealHom_eq_coe,
      Pi.smul_apply,smul_eq_mul]; exact K0_mode ν h k s
  have := congrFun (cfc_eigen sa Real.sqrt hv) s
  rw [freeRoot_cfc hν]
  simpa only [mulVec,dotProduct,complexStiffness,map_apply,Complex.ofRealHom_eq_coe,Pi.smul_apply,
    smul_eq_mul] using this

end

end SlabHeat3D.EulerSum
