import SlabHeat3D.M4DirSchur
import SlabHeat3D.BareStencil

/-!
# M4: the polarization-diagonal value of the first-order term is `v_s∂_xa_s`

directional.tex, le:dir-transport: "on the infinite constant-mass lattice the linear part is the
symmetric product of the layer index `X` with `∂_xa`, divided by `n`, plus a translation-invariant
matrix divided by `n` … `[X,isΩ]=-s∂_1Ω` gives the diagonal value `v_s∂_xa_s`".

With the frozen first-order matrix of `mid_comm_first` (coefficient derivative times the central
normal difference of the profile), the value on `e_{k,s}` is
`s·(∂_1Ω)·∂_x(Ω^2E+sΩO)`, where in Lean's characters `χ_k(x)=e^{-iθx}` the normal character is
`χ_k(-e)=e^{iθ}`, so `χ_k(-e)-χ_k(e)=2i\sin θ` and `∂_θΩ=\sin θ/Ω` (`bareFreq_deriv`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped ComplexConjugate
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

theorem normal_char (k : SlabGrid n M) : slabChar k (-(normalUnit n M))=fourier 1 (gridAngle k.1) := by
  rw [← grid_character]
  simp [slabChar,normalUnit,faceCharacter]

theorem normal_char' (k : SlabGrid n M) : slabChar k (normalUnit n M)=conj (fourier 1 (gridAngle k.1)) := by
  rw [← normal_char,slab_char_conj,neg_neg]

theorem perHat_smul (c : ℝ) (f : I → ℝ) (k : SlabGrid n M) : perHat (fun d => c*f d) k=c*perHat f k := by
  simp only [perHat,Complex.ofReal_mul,mul_sum]; exact sum_congr rfl fun d _ => by ring

theorem perHat_even {f : I → ℝ} (hf : ∀ d,f (-d)=f d) (k : SlabGrid n M) : conj (perHat f k)=perHat f k := by
  rw [← perHat_neg]; congr 1; funext d; exact hf d

theorem perHat_odd {f : I → ℝ} (hf : ∀ d,f (-d)=-f d) (k : SlabGrid n M) : conj (perHat f k)=-perHat f k := by
  rw [← perHat_neg]
  have : (fun d => f (-d))=fun d => (-1)*f d := by funext d; rw [hf]; ring
  rw [this,perHat_smul]; push_cast; ring

/-- **The polarization-diagonal value of the frozen first-order term.** -/
theorem diag_first {ν : ℝ} (hν : 0<ν) (fE fO : I → ℝ) (hE : ∀ d,fE (-d)=fE d) (hO : ∀ d,fO (-d)=-fO d)
    (cE cO : ℝ) (k : SlabGrid n M) (s : Bool) :
    ∑ x,conj (pe (k,s) x)*cAct (fromBlocks 0
      ((1/2:ℝ) • (bareRoot ν n M*perK (fun d => cE*(fE (d-normalUnit n M)-fE (d+normalUnit n M)))))
      ((1/2:ℝ) • ((perK (fun d => cE*(fE (d-normalUnit n M)-fE (d+normalUnit n M))))ᵀ*bareRoot ν n M))
      (-((1/2:ℝ) • (perK (fun d => cO*(fO (d-normalUnit n M)-fO (d+normalUnit n M)))+
        (perK (fun d => cO*(fO (d-normalUnit n M)-fO (d+normalUnit n M))))ᵀ)))) (pe (k,s)) x=
      waveSign s*((fourier 1 (gridAngle k.1)).im/(bareFrequency ν (gridPoint 0 k):ℂ))*
        ((bareFrequency ν (gridPoint 0 k):ℂ)^2*(cE*perHat fE k)-
          Complex.I*waveSign s*(bareFrequency ν (gridPoint 0 k):ℂ)*(cO*perHat fO k)) := by
  set e := normalUnit n M
  set DE : I → ℝ := fun d => cE*(fE (d-e)-fE (d+e))
  set DO : I → ℝ := fun d => cO*(fO (d-e)-fO (d+e))
  have split : fromBlocks 0 ((1/2:ℝ) • (bareRoot ν n M*perK DE)) ((1/2:ℝ) • ((perK DE)ᵀ*bareRoot ν n M))
      (-((1/2:ℝ) • (perK DO+(perK DO)ᵀ)))=
      fromBlocks 0 ((1/2:ℝ) • (bareRoot ν n M*perK DE)) ((1/2:ℝ) • ((perK DE)ᵀ*bareRoot ν n M)) 0+
        fromBlocks 0 0 0 (-((1/2:ℝ) • (perK DO+(perK DO)ᵀ))) := by
    rw [fromBlocks_add]; simp
  rw [split,cAct_add]
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  rw [drift_diag hν DE k s,driftO_diag DO k s]
  have hDE : perHat DE k=cE*(perHat fE k*(slabChar k (-e)-slabChar k e)) := by
    rw [perHat_smul (f:=fun d => fE (d-e)-fE (d+e)),perHat_central]
  have hDO : perHat DO k=cO*(perHat fO k*(slabChar k (-e)-slabChar k e)) := by
    rw [perHat_smul (f:=fun d => fO (d-e)-fO (d+e)),perHat_central]
  rw [hDE,hDO,normal_char,normal_char']
  set w := fourier 1 (gridAngle k.1)
  set Ω : ℂ := (bareFrequency ν (gridPoint 0 k):ℂ)
  have hΩ : Ω ≠ 0 := by
    simp only [Ω]; exact_mod_cast (bare_frequency_pos hν _).ne'
  have hw : (w.im:ℂ)=(w-conj w)/(2*Complex.I) := by
    rw [Complex.sub_conj]; push_cast; field_simp
  have cE' := perHat_even hE k
  have cO' := perHat_odd hO k
  simp only [map_mul,map_sub,Complex.conj_ofReal,Complex.conj_conj,cE',cO']
  rw [hw]
  have hs := waveSign_sq s
  field_simp
  ring_nf
  rw [Complex.I_sq] at *
  have : Complex.I^4=1 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,Complex.I_sq]; norm_num
  simp only [hs,this,Complex.I_sq]
  ring_nf

theorem fourier_unitAngle (y : ℝ) : fourier 1 (unitAngle y)=Complex.exp ((2*Real.pi*y:ℝ)*Complex.I) := by
  rw [unitAngle,fourier_coe_apply]
  congr 1; push_cast; field_simp

/-- **The velocity factor is `∂_θΩ`**: at the grid angle `θ_k=2πk_1/(n+1)`, the factor
`Im χ_k(-e)/Ω` of `diag_first` is the derivative in `θ` of `Ω=\sqrt{m+2-2\cos θ}`, so the value of
`diag_first` is `s·∂_θΩ·∂_xa_s`, i.e. `v_s∂_xa_s` in Lean's `θ` coordinates (`v_s(k)=-s∂_1Ω(k)` at
`k=-θ` in the paper). -/
theorem bareFreq_deriv {ν : ℝ} (hν : 0<ν) (k : SlabGrid n M) :
    HasDerivAt (fun θ => Real.sqrt (limitingNormalMass ν (gridAngle k.2.1) (gridAngle k.2.2)+2-2*Real.cos θ))
      ((fourier 1 (gridAngle k.1)).im/bareFrequency ν (gridPoint 0 k)) (2*Real.pi*((k.1.val:ℝ)/(n+1))) := by
  set m := limitingNormalMass ν (gridAngle k.2.1) (gridAngle k.2.2)
  set θ := 2*Real.pi*((k.1.val:ℝ)/(n+1))
  have hg : gridAngle k.1=unitAngle ((k.1.val:ℝ)/(n+1)) := by
    rw [gridAngle]; push_cast; rfl
  have hf : fourier 1 (gridAngle k.1)=Complex.exp ((θ:ℝ)*Complex.I) := by rw [hg,fourier_unitAngle]
  have him : (fourier 1 (gridAngle k.1)).im=Real.sin θ := by rw [hf,Complex.exp_ofReal_mul_I_im]
  have hre : (fourier 1 (gridAngle k.1)).re=Real.cos θ := by rw [hf,Complex.exp_ofReal_mul_I_re]
  have hfreq : bareFrequency ν (gridPoint 0 k)=Real.sqrt (m+2-2*Real.cos θ) := by
    rw [bareFrequency,← hre]; rfl
  have hpos : 0 < m+2-2*Real.cos θ := by
    have := bare_frequency_pos hν (gridPoint 0 k)
    rw [hfreq] at this; exact Real.sqrt_pos.mp this
  have hin : HasDerivAt (fun θ => m+2-2*Real.cos θ) (2*Real.sin θ) θ := by
    have := ((Real.hasDerivAt_cos θ).const_mul 2).const_sub (m+2)
    convert this using 1; ring
  have h := hin.sqrt hpos.ne'
  rw [him,hfreq]
  convert h using 1
  field_simp

local notation "J" => SlabCoord I

/-- Different wave numbers do not pair under a translation-invariant block matrix. -/
theorem blk_off_k (A B C D : Matrix I I ℝ) {k k' : SlabGrid n M} (hk : k' ≠ k) {α b c d : ℂ}
    (hA : cAct A (slabChar k)=α • slabChar k) (hB : cAct B (slabChar k)=b • slabChar k)
    (hC : cAct C (slabChar k)=c • slabChar k) (hD : cAct D (slabChar k)=d • slabChar k) (s s' : Bool) :
    ∑ x,conj (pe (k',s') x)*cAct (fromBlocks A B C D) (pe (k,s)) x=0 := by
  have pe_eq : ∀ s : Bool,pe (k,s)=Sum.elim ((vc n M*energyPolar s false) • slabChar k)
      ((vc n M*energyPolar s true) • slabChar k) := fun s => by
    funext x; rcases x with x|x <;> simp [pe] <;> ring
  rw [pe_eq s,cAct_fromBlocks]
  simp only [cAct_smulv,hA,hB,hC,hD,smul_smul]
  have orth := slab_char_orth (n:=n) (M:=M) k' k
  rw [if_neg hk] at orth
  rw [Fintype.sum_sum_type]
  simp only [pe,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  have e2 : ∀ (u w w' : ℂ),∑ x : I,conj (vc n M)*conj (slabChar k' x)*u*(w*slabChar k x+w'*slabChar k x)=
      conj (vc n M)*u*(w+w')*∑ x : I,conj (slabChar k' x)*slabChar k x := by
    intro u w w'; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [e2,e2,orth]; ring

/-- Matrices are determined by their pairings on the basis `e_β`. -/
theorem mat_of_pairs {A B : Matrix J J ℝ}
    (h : ∀ β β',∑ x,conj (pe β' x)*cAct A (pe β) x=∑ x,conj (pe β' x)*cAct B (pe β) x) : A=B := by
  refine mat_ext fun β' y => ?_
  have hrec : ∀ (C : Matrix J J ℝ),∑ x,conj (pe β' x)*(C x y:ℂ)=
      ∑ β,(∑ x,conj (pe β' x)*cAct C (pe β) x)*conj (pe β y) := by
    intro C
    have hc := pe_compl (n:=n) (M:=M)
    simp only [cAct,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have : ∀ β z,conj (pe β' x)*((C x z : ℂ)*pe β z)*conj (pe β y)=
        conj (pe β' x)*(C x z : ℂ)*(pe β z*conj (pe β y)) := fun _ _ => by ring
    simp only [this]
    rw [sum_comm]
    simp only [← mul_sum]
    have : ∀ z,conj (pe β' x)*(C x z : ℂ)*∑ i,pe i z*conj (pe i y)=if z=y then conj (pe β' x)*(C x z : ℂ) else 0 := by
      intro z; rw [hc z y]; split_ifs <;> ring
    rw [sum_congr rfl fun z _ => this z]
    simp
  rw [hrec A,hrec B]
  exact sum_congr rfl fun β _ => by rw [h β β']

/-- **The polarization-diagonal half of a translation-invariant block matrix is the sampled
multiplier of its diagonal values**: `½(F-SFS)=polMat σ`, `σ_β=⟨e_β,Fe_β⟩`. -/
theorem diag_half_polMat (A B C D : Matrix I I ℝ) (lA lB lC lD : SlabGrid n M → ℂ)
    (hA : ∀ k,cAct A (slabChar k)=lA k • slabChar k) (hB : ∀ k,cAct B (slabChar k)=lB k • slabChar k)
    (hC : ∀ k,cAct C (slabChar k)=lC k • slabChar k) (hD : ∀ k,cAct D (slabChar k)=lD k • slabChar k) :
    (1/2:ℝ) • (fromBlocks A B C D-rotS*fromBlocks A B C D*rotS)=
      polMat (fun β => ∑ x,conj (pe β x)*cAct (fromBlocks A B C D) (pe β) x) := by
  have hG : (1/2:ℝ) • (fromBlocks A B C D-rotS*fromBlocks A B C D*rotS)=
      fromBlocks ((1/2:ℝ) • (A+D)) ((1/2:ℝ) • (B-C)) ((1/2:ℝ) • (C-B)) ((1/2:ℝ) • (A+D)) := by
    rw [rotS,fromBlocks_multiply,fromBlocks_multiply]
    ext (i|i) (j|j) <;> simp <;> ring
  set F := fromBlocks A B C D
  set σ : SlabGrid n M × Bool → ℂ := fun β => ∑ x,conj (pe β x)*cAct F (pe β) x
  have cconj : ∀ (w : J → ℂ) x,cAct F (fun y => conj (w y)) x=conj (cAct F w x) := by
    intro w x; simp only [cAct,map_sum,map_mul,Complex.conj_ofReal]
  have hσ : ∀ β,σ (flipB β)=conj (σ β) := by
    intro β
    have e : pe (flipB β)=fun x => conj (pe β x) := by funext x; rw [pe_conj]
    simp only [σ,e,cconj,map_sum,map_mul,Complex.conj_conj]
  have hP := polMat_left hσ
  have hO := pe_orth (n:=n) (M:=M)
  have rhs : ∀ β β',∑ x,conj (pe β' x)*cAct (polMat σ) (pe β) x=σ β'*(if β'=β then 1 else 0) := by
    intro β β'
    simp only [cAct,mul_sum]
    rw [sum_comm]
    have : ∀ y,∑ x,conj (pe β' x)*((polMat σ x y:ℂ)*pe β y)=(∑ x,conj (pe β' x)*(polMat σ x y:ℂ))*pe β y := by
      intro y; rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
    simp only [this,hP β']
    rw [← hO β' β,mul_sum]; exact sum_congr rfl fun y _ => by ring
  have eig : ∀ (X Y : Matrix I I ℝ) (lX lY : SlabGrid n M → ℂ) (c : ℝ),
      (∀ k,cAct X (slabChar k)=lX k • slabChar k) → (∀ k,cAct Y (slabChar k)=lY k • slabChar k) →
      ∀ k,cAct (c • (X+Y)) (slabChar k)=((c:ℂ)*(lX k+lY k)) • slabChar k := by
    intro X Y lX lY c hX hY k
    rw [cAct_smul,cAct_add,hX,hY,← add_smul,smul_smul]
  have eig' : ∀ (X Y : Matrix I I ℝ) (lX lY : SlabGrid n M → ℂ) (c : ℝ),
      (∀ k,cAct X (slabChar k)=lX k • slabChar k) → (∀ k,cAct Y (slabChar k)=lY k • slabChar k) →
      ∀ k,cAct (c • (X-Y)) (slabChar k)=((c:ℂ)*(lX k-lY k)) • slabChar k := by
    intro X Y lX lY c hX hY k
    rw [sub_eq_add_neg,cAct_smul,cAct_add,cAct_neg,hX,hY,← neg_smul,← add_smul,smul_smul,← sub_eq_add_neg]
  have gAD := eig A D lA lD (1/2) hA hD
  have gBC := eig' B C lB lC (1/2) hB hC
  have gCB := eig' C B lC lB (1/2) hC hB
  rw [hG]
  refine mat_of_pairs fun β β' => ?_
  rw [rhs]
  obtain ⟨k,s⟩ := β
  obtain ⟨k',s'⟩ := β'
  by_cases hk : k'=k
  · subst hk
    rw [blk_entry _ _ _ _ k' (gAD k') (gBC k') (gCB k') (gAD k') s s']
    simp only [σ]
    rw [blk_entry _ _ _ _ k' (hA k') (hB k') (hC k') (hD k') s' s']
    obtain ⟨p1,p2⟩ := polar_vals s
    obtain ⟨q1,q2⟩ := polar_vals s'
    have h2 : (Real.sqrt 2:ℂ)^2=2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
    have h2' : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
    cases s <;> cases s' <;> simp [p1,p2,q1,q2,waveSign,map_div₀,Complex.conj_ofReal] <;> field_simp <;>
      ring_nf <;> simp [Complex.I_sq,h2] <;> ring
  · rw [blk_off_k _ _ _ _ hk (gAD k) (gBC k) (gCB k) (gAD k) s s']
    have : ((k',s'):SlabGrid n M × Bool) ≠ (k,s) := fun h => hk (congrArg Prod.fst h)
    rw [if_neg this,mul_zero]

/-- **The periodic first-order matrix reads out `v_s∂_xa_s`**: the polarization-diagonal half of
the frozen first-order matrix of `diag_first` is the multiplier sampled from
`s·∂_θΩ·(Ω^2c_E\hat f_E-isΩc_O\hat f_O)` (`bareFreq_deriv`), i.e. the periodically sampled wave-number
factor of `[v_s∂_xa_s]`. -/
theorem first_polMat {ν : ℝ} (hν : 0<ν) (fE fO : I → ℝ) (hE : ∀ d,fE (-d)=fE d) (hO : ∀ d,fO (-d)=-fO d)
    (cE cO : ℝ) :
    let DE : I → ℝ := fun d => cE*(fE (d-normalUnit n M)-fE (d+normalUnit n M))
    let DO : I → ℝ := fun d => cO*(fO (d-normalUnit n M)-fO (d+normalUnit n M))
    let F := fromBlocks 0 ((1/2:ℝ) • (bareRoot ν n M*perK DE)) ((1/2:ℝ) • ((perK DE)ᵀ*bareRoot ν n M))
      (-((1/2:ℝ) • (perK DO+(perK DO)ᵀ)))
    (1/2:ℝ) • (F-rotS*F*rotS)=polMat (fun β => waveSign β.2*((fourier 1 (gridAngle β.1.1)).im/
      (bareFrequency ν (gridPoint 0 β.1):ℂ))*((bareFrequency ν (gridPoint 0 β.1):ℂ)^2*(cE*perHat fE β.1)-
        Complex.I*waveSign β.2*(bareFrequency ν (gridPoint 0 β.1):ℂ)*(cO*perHat fO β.1))) := by
  intro DE DO F
  have hU := root_char' (n:=n) (M:=M) hν
  have hDE := perK_char DE
  have hDEt : ∀ k,cAct (perK DE)ᵀ (slabChar k)=conj (perHat DE k) • slabChar k := by
    intro k; rw [perK_transpose,perK_char,perHat_neg]
  have hDOt : ∀ k,cAct (perK DO)ᵀ (slabChar k)=conj (perHat DO k) • slabChar k := by
    intro k; rw [perK_transpose,perK_char,perHat_neg]
  have h := diag_half_polMat (0 : Matrix I I ℝ) ((1/2:ℝ) • (bareRoot ν n M*perK DE))
    ((1/2:ℝ) • ((perK DE)ᵀ*bareRoot ν n M)) (-((1/2:ℝ) • (perK DO+(perK DO)ᵀ)))
    (fun _ => 0) (fun k => ((1/2:ℝ):ℂ)*(bareFrequency ν (gridPoint 0 k)*perHat DE k))
    (fun k => ((1/2:ℝ):ℂ)*(conj (perHat DE k)*bareFrequency ν (gridPoint 0 k)))
    (fun k => -(((1/2:ℝ):ℂ)*(perHat DO k+conj (perHat DO k))))
    (fun k => by rw [cAct_zero'])
    (fun k => by rw [cAct_smul,cAct_mul,hDE,cAct_smulv,hU,smul_smul,smul_smul]; ring_nf)
    (fun k => by rw [cAct_smul,cAct_mul,hU,cAct_smulv,hDEt,smul_smul,smul_smul]; ring_nf)
    (fun k => by rw [cAct_neg,cAct_smul,cAct_add,perK_char,hDOt,← add_smul,smul_smul,neg_smul])
  refine h.trans (congrArg polMat (funext fun β => ?_))
  exact diag_first hν fE fO hE hO cE cO β.1 β.2

/-- The position multiplier `c(l/n)` on one component. -/
def posMul (c : ℝ → ℝ) : Matrix I I ℝ := diagonal (fun l => c (((l.1:ℕ):ℝ)/n))

theorem symprod_apply (c : ℝ → ℝ) (P : Matrix I I ℝ) (l l' : I) :
    ((1/2:ℝ) • (posMul (n:=n) (M:=M) c*P+P*posMul c) : Matrix I I ℝ) l l'=
      (1/2)*(c (((l.1:ℕ):ℝ)/n)+c (((l'.1:ℕ):ℝ)/n))*P l l' := by
  simp [posMul,Matrix.diagonal_mul,Matrix.mul_diagonal]; ring

/-- **A midpoint kernel is the symmetric product of its position factor with the periodic kernel**,
up to `O(L R/n)` in the interior and a face term from the corner blocks (directional.tex, the
realization and `[a]_i`: "the symmetric product of the position factors and the periodically
sampled wave-number factors"). -/
theorem sym_mid_form {c : ℝ → ℝ} {L c0 : ℝ} (hL : 0 ≤ L) (hc : ∀ x y,|c x-c y| ≤ L*|x-y|) (hc0 : ∀ x,|c x| ≤ c0)
    {R : ℕ} (hR : 2*R<n+1) {f : ℤ → Face M → ℝ} (hf : NRange R f) {F1 : ℝ}
    (hF : ∀ v : I,∑ u : I,(abs (f ((v.1:ℕ)-(u.1:ℕ):ℤ) (v.2-u.2))) ≤ F1)
    (hF' : ∀ v : I,∑ u : I,(abs (f ((u.1:ℕ)-(v.1:ℕ):ℤ) (u.2-v.2))) ≤ F1)
    (hW : ∀ v : I,∑ u : I,(abs (wrapP f (v-u))) ≤ F1) (hW' : ∀ v : I,∑ u : I,(abs (wrapP f (u-v))) ≤ F1)
    {t : ℝ} (ht : 0<t) (x z : I → ℝ) :
    |∑ l,∑ l',x l*(midK n c f-(1/2:ℝ) • (posMul c*perK (wrapP f)+perK (wrapP f)*posMul c) : Matrix I I ℝ) l l'*z l'| ≤
      L*R/(2*n)*F1*((1/2)*∑ l,x l^2+(1/2)*∑ l,z l^2)+
        c0*F1*((1/2)*∑ l,rhoF t R l*x l^2+(1/2)*∑ l,rhoF t R l*z l^2) := by
  have hc00 : 0 ≤ c0 := (abs_nonneg _).trans (hc0 0)
  have hF0 : 0 ≤ F1 := (sum_nonneg fun u _ => abs_nonneg _).trans (hF (Classical.arbitrary I))
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  set k1 := L*R/(2*n)
  have hk1 : 0 ≤ k1 := by positivity
  set sh : I → ℝ := fun l => if depthR l ≤ R then 1 else 0
  set A : I → I → ℝ := fun l l' => k1*(abs (f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)))+
    c0*(sh l*sh l')*(abs (wrapP f (l-l')))
  have hsh0 : ∀ l,0 ≤ sh l := fun l => by simp only [sh]; split_ifs <;> norm_num
  have hsh1 : ∀ l,sh l ≤ 1 := fun l => by simp only [sh]; split_ifs <;> norm_num
  have hA0 : ∀ l l',0 ≤ A l l' := fun l l' => by
    have := mul_nonneg (hsh0 l) (hsh0 l'); positivity
  -- pointwise bound on the entries
  have pt : ∀ l l',|(midK n c f-(1/2:ℝ) • (posMul c*perK (wrapP f)+perK (wrapP f)*posMul c) : Matrix I I ℝ) l l'| ≤ A l l' := by
    intro l l'
    rw [sub_apply,symprod_apply]
    have hl := l.1.isLt; have hl' := l'.1.isLt
    by_cases hnc : ((l.1:ℕ):ℤ)-(l'.1:ℕ)<n+1-R ∧ ((l'.1:ℕ):ℤ)-(l.1:ℕ)<n+1-R
    · -- not a corner pair: compare coefficients
      have hper := mid_eq_per hf hR l l' hnc
      simp only [midK,one_mul] at hper
      rw [show perK (wrapP f) l l'=f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2) from by rw [← hper]]
      simp only [midK]
      set a : ℝ := ((l.1:ℕ):ℝ); set a' : ℝ := ((l'.1:ℕ):ℝ)
      set fv := f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)
      by_cases hr : (|((l.1:ℕ):ℤ)-((l'.1:ℕ):ℤ)|) ≤ R
      · have e : c ((a+a')/(2*n))*fv-(1/2)*(c (a/n)+c (a'/n))*fv=
            ((1/2)*((c ((a+a')/(2*n))-c (a/n))+(c ((a+a')/(2*n))-c (a'/n))))*fv := by ring
        rw [e,abs_mul]
        have h1 := hc ((a+a')/(2*n)) (a/n)
        have h2 := hc ((a+a')/(2*n)) (a'/n)
        have hd : |a-a'| ≤ R := by
          have : ((|((l.1:ℕ):ℤ)-((l'.1:ℕ):ℤ)|:ℤ):ℝ) ≤ (R:ℝ) := by exact_mod_cast hr
          push_cast at this; exact this
        have q1 : |(a+a')/(2*n)-a/n| ≤ R/(2*n) := by
          rcases eq_or_lt_of_le hn0 with h0|h0
          · rw [← h0]; simp
          · rw [show (a+a')/(2*n)-a/n=(a'-a)/(2*n) by field_simp; ring,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*n)]
            rw [abs_sub_comm]; gcongr
        have q2 : |(a+a')/(2*n)-a'/n| ≤ R/(2*n) := by
          rcases eq_or_lt_of_le hn0 with h0|h0
          · rw [← h0]; simp
          · rw [show (a+a')/(2*n)-a'/n=(a-a')/(2*n) by field_simp; ring,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*n)]
            gcongr
        have b : |(1/2)*((c ((a+a')/(2*n))-c (a/n))+(c ((a+a')/(2*n))-c (a'/n)))| ≤ k1 := by
          rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
          have := abs_add_le (c ((a+a')/(2*n))-c (a/n)) (c ((a+a')/(2*n))-c (a'/n))
          have m1 := mul_le_mul_of_nonneg_left q1 hL
          have m2 := mul_le_mul_of_nonneg_left q2 hL
          have : k1=L*(R/(2*n)) := by simp only [k1]; ring
          nlinarith
        have := mul_le_mul_of_nonneg_right b (abs_nonneg fv)
        have : 0 ≤ c0*(sh l*sh l')*(abs (wrapP f (l-l'))) := by have := mul_nonneg (hsh0 l) (hsh0 l'); positivity
        simp only [A]; linarith
      · have : fv=0 := hf _ _ (not_le.mp hr)
        rw [this]; simp only [mul_zero,sub_zero,abs_zero]; exact hA0 l l'
    · -- a corner pair: both layers are near a face
      have hz : f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)=0 := by
        refine hf _ _ ?_
        rcases not_and_or.mp hnc with h|h
        · exact lt_abs.mpr (Or.inl (by omega))
        · exact lt_abs.mpr (Or.inr (by omega))
      have hs : sh l=1 ∧ sh l'=1 := by
        simp only [sh]
        have dl : depthR l ≤ R ∧ depthR l' ≤ R := by
          unfold depthR
          rcases not_and_or.mp hnc with h|h
          · constructor
            · have : min l.1.val (n-l.1.val) ≤ R := by omega
              exact_mod_cast this
            · have : min l'.1.val (n-l'.1.val) ≤ R := by omega
              exact_mod_cast this
          · constructor
            · have : min l.1.val (n-l.1.val) ≤ R := by omega
              exact_mod_cast this
            · have : min l'.1.val (n-l'.1.val) ≤ R := by omega
              exact_mod_cast this
        rw [if_pos dl.1,if_pos dl.2]; simp
      simp only [midK,hz,mul_zero,zero_sub,abs_neg,perK]
      simp only [A,hs.1,hs.2,hz,abs_zero,mul_zero,zero_add,mul_one]
      rw [abs_mul]
      have : |(1/2)*(c (((l.1:ℕ):ℝ)/n)+c (((l'.1:ℕ):ℝ)/n))| ≤ c0 := by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
        have := abs_add_le (c (((l.1:ℕ):ℝ)/n)) (c (((l'.1:ℕ):ℝ)/n))
        linarith [hc0 (((l.1:ℕ):ℝ)/n),hc0 (((l'.1:ℕ):ℝ)/n)]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  -- row and column bounds
  have row : ∀ l,∑ l',A l l' ≤ k1*F1+c0*F1*rhoF t R l := by
    intro l
    have h1 := mul_le_mul_of_nonneg_left (hF l) hk1
    have h2 : ∑ l',sh l*sh l'*(abs (wrapP f (l-l'))) ≤ F1*rhoF t R l := by
      have : ∀ l',sh l*sh l'*(abs (wrapP f (l-l'))) ≤ sh l*(abs (wrapP f (l-l'))) := by
        intro l'
        have := mul_le_mul_of_nonneg_left (hsh1 l') (hsh0 l)
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      refine (sum_le_sum fun l' _ => this l').trans ?_
      rw [← mul_sum]
      have hrf : sh l ≤ rhoF t R l := by
        simp only [sh]; split_ifs with h
        · exact one_le_rhoF ht h
        · unfold rhoF; positivity
      have := mul_le_mul hrf (hW l) (sum_nonneg fun u _ => abs_nonneg _) (by unfold rhoF; positivity)
      linarith
    have e : ∑ l',A l l'=k1*∑ l' : I,(abs (f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)))+
        c0*∑ l' : I,sh l*sh l'*(abs (wrapP f (l-l'))) := by
      simp only [A,sum_add_distrib,mul_sum]; congr 1 <;> exact sum_congr rfl fun _ _ => by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hc00
    nlinarith
  have col : ∀ l',∑ l,A l l' ≤ k1*F1+c0*F1*rhoF t R l' := by
    intro l'
    have h1 := mul_le_mul_of_nonneg_left (hF' l') hk1
    have h2 : ∑ l,sh l*sh l'*(abs (wrapP f (l-l'))) ≤ F1*rhoF t R l' := by
      have : ∀ l,sh l*sh l'*(abs (wrapP f (l-l'))) ≤ sh l'*(abs (wrapP f (l-l'))) := by
        intro l
        have := mul_le_mul_of_nonneg_right (hsh1 l) (hsh0 l')
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      refine (sum_le_sum fun l _ => this l).trans ?_
      rw [← mul_sum]
      have hrf : sh l' ≤ rhoF t R l' := by
        simp only [sh]; split_ifs with h
        · exact one_le_rhoF ht h
        · unfold rhoF; positivity
      have := mul_le_mul hrf (hW' l') (sum_nonneg fun u _ => abs_nonneg _) (by unfold rhoF; positivity)
      linarith
    have e : ∑ l,A l l'=k1*∑ l : I,(abs (f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)))+
        c0*∑ l : I,sh l*sh l'*(abs (wrapP f (l-l'))) := by
      simp only [A,sum_add_distrib,mul_sum]; congr 1 <;> exact sum_congr rfl fun _ _ => by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 hc00
    nlinarith
  calc _ ≤ ∑ l,∑ l',A l l'*(abs (x l))*(abs (z l')) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun l' _ => ?_))
        rw [abs_mul,abs_mul]
        have := pt l l'
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (abs_nonneg (x l))) (abs_nonneg (z l'))
        linarith
    _ ≤ (1/2)*∑ l,(k1*F1+c0*F1*rhoF t R l)*x l^2+(1/2)*∑ l,(k1*F1+c0*F1*rhoF t R l)*z l^2 :=
        wschur_le A hA0 _ _ row col x z
    _=_ := by
        simp only [add_mul,sum_add_distrib,← mul_sum]
        have e1 : ∑ l,c0*F1*rhoF t R l*x l^2=c0*F1*∑ l,rhoF t R l*x l^2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have e2 : ∑ l,c0*F1*rhoF t R l*z l^2=c0*F1*∑ l,rhoF t R l*z l^2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [e1,e2]; ring

/-- **Position factors commute with exponentially local kernels up to `O(L/n)`** with the weight
`ρ_0=2/t+(n+1)e^{-td/2}` (directional.tex, (P2): "commuting fixed smooth position multipliers
costs `n^{-1}`…"). -/
theorem posComm_form (W : Matrix I I ℝ) {Q t : ℝ} (hQ : 0 ≤ Q) (ht : 0<t)
    (hW : ∀ i j,|W i j| ≤ Q*Real.exp (-t*torusSteps i j)) {c : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x y,|c x-c y| ≤ L*|x-y|) (x z : I → ℝ) :
    |∑ l,∑ l',x l*(W*posMul c-posMul c*W : Matrix I I ℝ) l l'*z l'| ≤
      L/n*(Q*(2*(1+1/(t/2)))^3)*((1/2)*∑ l,rho0 t l*x l^2+(1/2)*∑ l,rho0 t l*z l^2) := by
  set Qc := Q*(2*(1+1/(t/2)))^3
  have hQc : 0 ≤ Qc := by positivity
  have hLn : 0 ≤ L/n := by positivity
  set A : I → I → ℝ := fun l l' => L/n*((abs (W l l'))*(abs (((l'.1:ℕ):ℝ)-((l.1:ℕ):ℝ))))
  have hA0 : ∀ l l',0 ≤ A l l' := fun l l' => by positivity
  have pt : ∀ l l',|(W*posMul c-posMul c*W : Matrix I I ℝ) l l'| ≤ A l l' := by
    intro l l'
    simp only [sub_apply,posMul,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rw [show W l l'*c (((l'.1:ℕ):ℝ)/n)-c (((l.1:ℕ):ℝ)/n)*W l l'=W l l'*(c (((l'.1:ℕ):ℝ)/n)-c (((l.1:ℕ):ℝ)/n)) by ring,
      abs_mul]
    have h := hc (((l'.1:ℕ):ℝ)/n) (((l.1:ℕ):ℝ)/n)
    have e : |((l'.1:ℕ):ℝ)/n-((l.1:ℕ):ℝ)/n|=(abs (((l'.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))/n := by
      rw [← sub_div,abs_div,Nat.abs_cast]
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h (abs_nonneg (W l l'))
    simp only [A]
    calc _ ≤ (abs (W l l'))*(L*((abs (((l'.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))/n)) := this
      _=_ := by ring
  have row : ∀ l,∑ l',A l l' ≤ L/n*Qc*rho0 t l := by
    intro l
    simp only [A,← mul_sum]
    have := moment_row W hQ ht hW l
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hLn
  have col : ∀ l',∑ l,A l l' ≤ L/n*Qc*rho0 t l' := by
    intro l'
    simp only [A,← mul_sum]
    have := moment_col W hQ ht hW l'
    have e : ∑ l,(abs (W l l'))*(abs (((l'.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))=∑ l,(abs (W l l'))*(abs (((l.1:ℕ):ℝ)-((l'.1:ℕ):ℝ))) :=
      sum_congr rfl fun l _ => by rw [abs_sub_comm]
    rw [e,mul_assoc]; exact mul_le_mul_of_nonneg_left this hLn
  calc _ ≤ ∑ l,∑ l',A l l'*(abs (x l))*(abs (z l')) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun l' _ => ?_))
        rw [abs_mul,abs_mul]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pt l l') (abs_nonneg (x l))) (abs_nonneg (z l'))
        linarith
    _ ≤ (1/2)*∑ l,L/n*Qc*rho0 t l*x l^2+(1/2)*∑ l,L/n*Qc*rho0 t l*z l^2 := wschur_le A hA0 _ _ row col x z
    _=_ := by
        have e1 : ∑ l,L/n*Qc*rho0 t l*x l^2=L/n*Qc*∑ l,rho0 t l*x l^2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have e2 : ∑ l,L/n*Qc*rho0 t l*z l^2=L/n*Qc*∑ l,rho0 t l*z l^2 := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [e1,e2]; ring

end
end SlabHeat3D
