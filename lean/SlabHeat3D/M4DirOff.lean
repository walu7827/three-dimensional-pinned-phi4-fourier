import SlabHeat3D.M4DirPer
import SlabHeat3D.M4GrLoc2

/-!
# M4: removal of the off-diagonal polarization part by a commutator

directional.tex, proof of le:dir-transport: "The remaining off-diagonal terms no longer carry the
factor `n` and are removed with precision (P2)", and (P2): "off-diagonal polarization terms are
removed by the commutator argument of Lemma le:gr-loc" ("write, as in Lemma offdiag-leg, `[J,H_i']`
on leg `i`, with divisor `±2iΩ`").

With `S=JW`, `W=Ω^{-1}` (so `S²=-1`, `SW=WS`, `J=SW^{-1}`), every one-leg matrix `F` splits into
its polarization diagonal `(F-SFS)/2` and off-diagonal `(F+SFS)/2`, and with `H=¼(FS-SF)W`
(the formula of `Hm_pos`)
`[J,H]=(F+SFS)/2+(X+SXS)/4`, `X=W^{-1}(FW-WF)` (`offdiag_comm`).
So the off-diagonal part is a commutator with `J` up to the commutator of `F` with `Ω^{-1}`, which
is `O(1/n)` for midpoint kernels with smooth coefficients. On the bare periodic lattice `S` is the
rotation `[[0,-1],[1,0]]` (`perS_eq`).
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section

section abstract
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The exact commutator identity for the off-diagonal part.** -/
theorem offdiag_comm {S W Wi F : Matrix X X ℝ} (hSS : S*S=-1) (hSW : S*W=W*S) (hWi : Wi*W=1) (hWi' : W*Wi=1) :
    (S*Wi)*((1/4:ℝ) • ((F*S-S*F)*W))-((1/4:ℝ) • ((F*S-S*F)*W))*(S*Wi)=
      (1/2:ℝ) • (F+S*F*S)+(1/4:ℝ) • (Wi*(F*W-W*F)+S*(Wi*(F*W-W*F))*S) := by
  have hSWi : S*Wi=Wi*S := by
    calc S*Wi=Wi*W*(S*Wi) := by rw [hWi,Matrix.one_mul]
      _=Wi*(S*W)*Wi := by rw [hSW]; simp only [Matrix.mul_assoc]
      _=Wi*S*(W*Wi) := by simp only [Matrix.mul_assoc]
      _=Wi*S := by rw [hWi',Matrix.mul_one]
  have hWSWi : W*S*Wi=S := by rw [← hSW,Matrix.mul_assoc,hWi',Matrix.mul_one]
  -- expand: ¼[S Wi F S W - S Wi S F W - F S W S Wi + S F W S Wi]
  have t1 : S*Wi*((F*S-S*F)*W)=S*Wi*F*S*W-S*Wi*S*F*W := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  have t2 : (F*S-S*F)*W*(S*Wi)=F*S*(W*S*Wi)-S*F*(W*S*Wi) := by
    simp only [Matrix.sub_mul,Matrix.mul_assoc]
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,t1,t2,hWSWi]
  have a1 : S*Wi*S*F*W=-(Wi*F*W) := by
    rw [hSWi,Matrix.mul_assoc Wi S S,hSS]; simp [Matrix.mul_assoc]
  have a2 : S*Wi*F*S*W=S*(Wi*F*W)*S := by
    simp only [Matrix.mul_assoc]; rw [← hSW]
  have a3 : F*S*S=-F := by rw [Matrix.mul_assoc,hSS]; simp
  rw [a1,a2,a3]
  have e : Wi*F*W=F+Wi*(F*W-W*F) := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc Wi W F,hWi,Matrix.one_mul,Matrix.mul_assoc]; abel
  rw [e]
  simp only [Matrix.mul_add,Matrix.add_mul,smul_add,smul_sub,smul_neg]
  module

end abstract

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The rotation `S=[[0,-1],[1,0]]`. -/
def rotS : Matrix J J ℝ := fromBlocks 0 (-1) 1 0

/-- `W^{-1}=diag(U,U)`. -/
def Wim (ν : ℝ) : Matrix J J ℝ := fromBlocks (bareRoot ν n M) 0 0 (bareRoot ν n M)

theorem rotS_sq : (rotS : Matrix J J ℝ)*rotS=-1 := by
  rw [rotS,fromBlocks_multiply,← fromBlocks_one,fromBlocks_neg]; simp

theorem root_unit {ν : ℝ} (hν : 0<ν) : IsUnit (bareRoot ν n M).det :=
  isUnit_iff_ne_zero.2 (bare_root_positive (n:=n) (M:=M) hν).det_pos.ne'

theorem Wim_Wm {ν : ℝ} (hν : 0<ν) : Wim (n:=n) (M:=M) ν*Wm ν=1 := by
  rw [Wim,Wm,fromBlocks_multiply,← fromBlocks_one]
  simp [Matrix.mul_nonsing_inv _ (root_unit hν)]

theorem Wm_Wim {ν : ℝ} (hν : 0<ν) : Wm (n:=n) (M:=M) ν*Wim ν=1 := by
  rw [Wim,Wm,fromBlocks_multiply,← fromBlocks_one]
  simp [Matrix.nonsing_inv_mul _ (root_unit hν)]

theorem rotS_Wm (ν : ℝ) : (rotS : Matrix J J ℝ)*Wm ν=Wm ν*rotS := by
  rw [rotS,Wm,fromBlocks_multiply,fromBlocks_multiply]; simp

/-- **On the bare periodic lattice `J=SW^{-1}`.** -/
theorem perGen_rot {ν : ℝ} (hν : 0<ν) : perGen ν n M=rotS*Wim ν := by
  rw [perGen,freeDrift,fromBlocks_transpose,rotS,Wim,fromBlocks_multiply]
  simp [bareRoot_symm hν]

/-- **The off-diagonal part of any one-leg matrix is a commutator with `J` up to `[F,Ω^{-1}]`.** -/
theorem per_offdiag {ν : ℝ} (hν : 0<ν) (F : Matrix J J ℝ) :
    perGen ν n M*((1/4:ℝ) • ((F*rotS-rotS*F)*Wm ν))-((1/4:ℝ) • ((F*rotS-rotS*F)*Wm ν))*perGen ν n M=
      (1/2:ℝ) • (F+rotS*F*rotS)+
        (1/4:ℝ) • (Wim ν*(F*Wm ν-Wm ν*F)+rotS*(Wim ν*(F*Wm ν-Wm ν*F))*rotS) := by
  rw [perGen_rot hν]
  exact offdiag_comm rotS_sq (rotS_Wm ν) (Wim_Wm hν) (Wm_Wim hν)

/-- `Ω^{-1}` is a periodic translation kernel. -/
theorem invRoot_perK {ν : ℝ} (hν : 0<ν) :
    (bareRoot ν n M)⁻¹=perK (fun d => (bareRoot ν n M)⁻¹ d 0) :=
  perK_of_char _ (fun k => (bareFrequency ν (gridPoint 0 k):ℂ)⁻¹) fun k => funext fun x => inv_char hν k x

/-- `Ω` is a periodic translation kernel. -/
theorem root_perK {ν : ℝ} (hν : 0<ν) : bareRoot ν n M=perK (fun d => bareRoot ν n M d 0) :=
  perK_of_char _ (fun k => (bareFrequency ν (gridPoint 0 k):ℂ)) fun k => root_char' hν k

end
end SlabHeat3D
