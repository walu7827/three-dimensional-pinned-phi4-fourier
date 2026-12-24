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

end
end SlabHeat3D
