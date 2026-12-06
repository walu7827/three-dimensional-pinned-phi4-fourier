import SlabHeat3D.NativeModeEvolution
import SlabHeat3D.FaceFourierRecovery
namespace SlabHeat3D
open Complex Matrix
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "Idx" => Site n M

def transverseFrequency (x : ZMod M) := 2*Real.pi*(x.val:ℝ)/(M:ℝ)

private theorem standard_re (x : ZMod M) : (ZMod.stdAddChar x).re=Real.cos (transverseFrequency x) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  have e : (2*Real.pi*Complex.I*x.val/M:ℂ)=((transverseFrequency x:ℝ):ℂ)*Complex.I := by
    unfold transverseFrequency; push_cast; ring
  rw [e,Complex.exp_ofReal_mul_I_re]

theorem transverse_symbol_cosine (k : Face M) :
    transverseSymbol k=((4-2*Real.cos (transverseFrequency k.1)-2*Real.cos (transverseFrequency k.2):ℝ):ℂ) := by
  have negc (j : ZMod M) : ZMod.stdAddChar (-j)=conj (ZMod.stdAddChar j) := by
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  have pair (j : ZMod M) : ZMod.stdAddChar j+ZMod.stdAddChar (-j)=((2*Real.cos (transverseFrequency j):ℝ):ℂ) := by
    rw [negc,Complex.add_conj,standard_re]
  have e : transverseSymbol k=
      4-(ZMod.stdAddChar k.1+ZMod.stdAddChar (-k.1))-(ZMod.stdAddChar k.2+ZMod.stdAddChar (-k.2)) := by
    simp [transverseSymbol,faceCharacter]; ring
  rw [e,pair,pair]; push_cast; ring

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "H₀" => physicalHartree n M hν hg hε hs

/-- Green-column initial condition with its exact transverse phase.
The native initial momentum vanishes. -/
theorem physical_mode_initial_column (i : Idx) (k : Face M) (l : Fin (n+1)) :
    let x : Phase n M := (H₀⁻¹.col i,0)
    let f := hartreeState U U⁻¹ 0 x
    let Q := faceFourier k f.1
    faceFourier k f.2 l=0 ∧
    ((ν^2+3*ε*hartreeProfile n M hν hg hε hs (l,0):ℝ):ℂ)*Q l+
        (g:ℂ)*(freeNormal Q l+transverseSymbol k*Q l)=
      if l=i.1 then faceCharacter k i.2 else 0 := by
  intro x f Q
  have initial := physical_hartree_state_initial hν hg hε hs x
  change f=x at initial
  dsimp only [Q]; rw [initial]
  refine ⟨by simp [x,faceFourier,complexLayerPair],?_⟩
  rw [←physical_transverse_stiffness hν hg hε hs]
  have solve : H₀ *ᵥ H₀⁻¹.col i=Pi.single i 1 :=
    physical_hartree_column_solve hν hg hε (fun j => ((physical_hartree_self_consistent (n:=n) (M:=M) hν hg hε hs).1 j).1.le) i
  change faceFourier k (H₀ *ᵥ H₀⁻¹.col i) l=_
  rw [solve]; classical
  rcases i with ⟨j,b⟩; by_cases h : l=j <;> simp [faceFourier,complexLayerPair,Pi.single_apply,Prod.mk.injEq,h,apply_ite Complex.ofReal,mul_ite]

/-- Exact finite Fourier reconstruction of the native covariance entry
whose maximum appears in the bound on the actual return. -/
theorem physical_position_mode_recovery (i : Idx) (l : Fin (n+1)) (x : Face M) (t : ℝ) :
    let q := (hartreeState U U⁻¹ t (H₀⁻¹.col i,0)).1
    (∑ k : Face M,faceCharacter k (-x)*faceFourier k q l)=
      (M:ℂ)^2*(positionReading U U⁻¹ t i (l,x):ℂ) := by
  intro q
  rw [physical_face_fourier_recovery,physical_native_position_covariance hν hg hε hs]

end
end SlabHeat3D
