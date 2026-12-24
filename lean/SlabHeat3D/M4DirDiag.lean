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
open Finset Matrix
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

end
end SlabHeat3D
