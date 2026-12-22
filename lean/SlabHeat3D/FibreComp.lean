import SlabHeat3D.ZeroGrid

/-! # M3, Lemma le:return-positive: the compression on one fibre

Paper (proof of Lemma le:return-positive): "At a fixed time `t` the
opposite-to-opposite compression consists of a multiplication and an integral
kernel. ... the multiplication is `3h_t(k)e^{-itΩ(p-k)}+3h_t(p-k)e^{itΩ(k)}`".

The fibre form `fibreForm` of `bare_form_fibres` is the real part of a
sesquilinear form `fibreC`. For symmetric coefficients the conjugate of the
fibre function at `p` is the fibre function at `-p` reflected,
`conj f_p(k)=f_{-p}(k-p)`, so the sum over fibres of the real parts is the sum
of the symmetrized forms `compC`. Each `compC p` is `4/V` times a grid form with
the paper's multiplication and an explicit kernel. At `p=0` it is the zero-fibre
form `zeroGridForm` for all complex fibre functions.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Filter Matrix MeasureTheory
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "V" => slabVolume n M
local notation "χ" => slabChar

theorem sqSym_conj {ν : ℝ} (p : 0<ν) (t : ℝ) (m : SlabGrid n M) : conj (sqSym ν t m)=sqSym ν t m :=
  symbol_real (h:=fun z => bareGridLine 0 (link205 ν t) z^2) (fun z => by simp only [line_neg p])
    (fun z => by simp only [map_pow,line_conj p]) m

theorem inv_freq_conj (ν : ℝ) (k : SlabGrid n M) :
    conj ((gridFreq ν k:ℂ)⁻¹)=(gridFreq ν k:ℂ)⁻¹ := by
  rw [map_inv₀,Complex.conj_ofReal]

theorem vol_conj : conj ((V:ℂ)⁻¹)=(V:ℂ)⁻¹ := by
  rw [map_inv₀,Complex.conj_ofReal]

section reindex
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sum_sub_l (p : G) (F : G → G → ℂ) : ∑ k,∑ k',F (p-k) k'=∑ k,∑ k',F k k' :=
  Fintype.sum_equiv (Equiv.subLeft p) (fun k => ∑ k',F (p-k) k') (fun k => ∑ k',F k k') fun _ => rfl

theorem sum_sub_r (p : G) (F : G → G → ℂ) : ∑ k,∑ k',F k (p-k')=∑ k,∑ k',F k k' :=
  Finset.sum_congr rfl fun k _ =>
    Fintype.sum_equiv (Equiv.subLeft p) (fun k' => F k (p-k')) (fun k' => F k k') fun _ => rfl

theorem sum_shift (p : G) (F : G → ℂ) : ∑ j,F (j+p)=∑ k,F k :=
  Fintype.sum_equiv (Equiv.addRight p) (fun j => F (j+p)) F fun _ => rfl

theorem sum2_shift (p : G) (F : G → G → ℂ) : ∑ j,∑ j',F (j+p) (j'+p)=∑ k,∑ k',F k k' := by
  rw [← sum_shift p (fun k => ∑ k',F k k')]
  exact Finset.sum_congr rfl fun j _ => sum_shift p (F (j+p))
end reindex

/-! ## The fibre form as the real part of a sesquilinear form -/

/-- The cross double sum on the fibre `p`. -/
def fibCross (ν t : ℝ) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) : ℂ :=
  ∑ k,∑ k',sqSym ν t (k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν (p-k):ℂ)⁻¹*
    (eSym ν t k'*f k'-conj (eSym ν t k')*f (p-k'))*
    conj (eSym ν t (p-k)*g k-conj (eSym ν t (p-k))*g (p-k)))

/-- The sesquilinear fibre form whose real part is `fibreForm`. -/
def fibreC (ν t : ℝ) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) : ℂ :=
  24*((V:ℂ)⁻¹^2*∑ k,gridCube205 ν t (p-k)*eSym ν t k*conj (g k)*f k)+
  72*(-(4:ℂ)⁻¹*(V:ℂ)⁻¹^3*fibCross ν t p g f)

theorem fibreForm_re (ν t : ℝ) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) :
    fibreForm ν t p g f=(fibreC ν t p g f).re := by
  unfold fibreForm fibreC fibCross
  rw [Complex.add_re,show (24:ℂ)=((24:ℝ):ℂ) by norm_num,show (72:ℂ)=((72:ℝ):ℂ) by norm_num,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]

/-- Conjugate reflection of a fibre function from `p` to `-p`. -/
def reflF (p : SlabGrid n M) (f : SlabGrid n M → ℂ) (j : SlabGrid n M) : ℂ := conj (f (j+p))

/-- For symmetric coefficients `conj f_p(k)=f_{-p}(k-p)`. -/
theorem fib_refl {Y : Matrix J J ℝ} (s : Yᵀ=Y) (p : SlabGrid n M) : fib Y (-p)=reflF p (fib Y p) := by
  funext j
  simp only [reflF,fib,pol_cj s]
  rw [show -(p-(j+p))=j by abel,show -(j+p)=-p-j by abel]

/-- **The compression on the fibre `p`**: the fibre form symmetrized with the conjugate of the
fibre `-p`. -/
def compC (ν t : ℝ) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) : ℂ :=
  (fibreC ν t p g f+conj (fibreC ν t (-p) (reflF p g) (reflF p f)))/2

/-- **The bare return on opposite parts is the sum of the fibre compressions.** -/
theorem bare_form_comp {ν : ℝ} (hν : 0<ν) (t : ℝ) {X Y : Matrix J J ℝ} (sX : Xᵀ=X) (sY : Yᵀ=Y) :
    (bareForm ν t (oppPart X) (oppPart Y):ℂ)=∑ p,compC ν t p (fib X p) (fib Y p) := by
  rw [bare_form_fibres hν t sX sY]
  push_cast
  simp_rw [fibreForm_re,Complex.re_eq_add_conj]
  unfold compC
  rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib]
  congr 2
  simp_rw [← fib_refl sX,← fib_refl sY]
  exact (Fintype.sum_equiv (Equiv.neg _) (fun p => conj (fibreC ν t (-p) (fib X (-p)) (fib Y (-p))))
    (fun p => conj (fibreC ν t p (fib X p) (fib Y p))) fun _ => rfl).symm

/-! ## The multiplication and the kernel -/

/-- The kernel of the cross double sum after moving both legs to `conj (g k) f k'`. -/
def fibCrossK (ν t : ℝ) (p k k' : SlabGrid n M) : ℂ :=
  sqSym ν t (k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν (p-k):ℂ)⁻¹)*(eSym ν t k'*conj (eSym ν t (p-k)))-
  sqSym ν t (p-k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν k:ℂ)⁻¹)*(eSym ν t k'*eSym ν t k)-
  sqSym ν t (k-(p-k'))*((gridFreq ν (p-k'):ℂ)⁻¹*(gridFreq ν (p-k):ℂ)⁻¹)*
    (conj (eSym ν t (p-k'))*conj (eSym ν t (p-k)))+
  sqSym ν t (p-k-(p-k'))*((gridFreq ν (p-k'):ℂ)⁻¹*(gridFreq ν k:ℂ)⁻¹)*
    (conj (eSym ν t (p-k'))*eSym ν t k)

theorem cross_p (ν t : ℝ) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) :
    fibCross ν t p g f=∑ k,∑ k',fibCrossK ν t p k k'*conj (g k)*f k' := by
  unfold fibCross
  set e := eSym ν t
  set w : SlabGrid n M → ℂ := fun k => (gridFreq ν k:ℂ)⁻¹
  set T1 : SlabGrid n M → SlabGrid n M → ℂ := fun k k' =>
    sqSym ν t (k-k')*(w k'*w (p-k))*(e k'*conj (e (p-k)))*(f k'*conj (g k))
  set T2 : SlabGrid n M → SlabGrid n M → ℂ := fun k k' =>
    sqSym ν t (k-k')*(w k'*w (p-k))*(e k'*e (p-k))*(f k'*conj (g (p-k)))
  set T3 : SlabGrid n M → SlabGrid n M → ℂ := fun k k' =>
    sqSym ν t (k-k')*(w k'*w (p-k))*(conj (e k')*conj (e (p-k)))*(f (p-k')*conj (g k))
  set T4 : SlabGrid n M → SlabGrid n M → ℂ := fun k k' =>
    sqSym ν t (k-k')*(w k'*w (p-k))*(conj (e k')*e (p-k))*(f (p-k')*conj (g (p-k)))
  have hT : ∀ k k',sqSym ν t (k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν (p-k):ℂ)⁻¹*
      (e k'*f k'-conj (e k')*f (p-k'))*conj (e (p-k)*g k-conj (e (p-k))*g (p-k)))=
      T1 k k'-T2 k k'-T3 k k'+T4 k k' := fun k k' => by
    simp only [T1,T2,T3,T4,w]
    rw [map_sub,map_mul,map_mul,Complex.conj_conj]
    ring
  simp_rw [hT,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [← sum_sub_l p T2,← sum_sub_r p T3,← sum_sub_r p T4,← sum_sub_l p (fun k k' => T4 k (p-k'))]
  simp_rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  simp only [T1,T2,T3,T4,w,fibCrossK,sub_sub_cancel]
  ring

/-- The paper's multiplication on the fibre `p`: `3h_t(p-k)e^{itΩ(k)}+3h_t(k)e^{-itΩ(p-k)}`. -/
def pMul (ν t : ℝ) (p k : SlabGrid n M) : ℂ :=
  3*(gridCube205 ν t (p-k)*eSym ν t k+gridCube205 ν t k*conj (eSym ν t (p-k)))

/-- The symmetrized cross kernel on the fibre `p`. -/
def pQ (ν t : ℝ) (p k k' : SlabGrid n M) : ℂ :=
  sqSym ν t (k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν (p-k):ℂ)⁻¹*(eSym ν t k'*conj (eSym ν t (p-k)))+
    (gridFreq ν k:ℂ)⁻¹*(gridFreq ν (p-k'):ℂ)⁻¹*(eSym ν t k*conj (eSym ν t (p-k'))))-
  sqSym ν t (k+k'-p)*((gridFreq ν k:ℂ)⁻¹*(gridFreq ν k':ℂ)⁻¹*(eSym ν t k*eSym ν t k')+
    (gridFreq ν (p-k):ℂ)⁻¹*(gridFreq ν (p-k'):ℂ)⁻¹*(conj (eSym ν t (p-k))*conj (eSym ν t (p-k'))))

/-- The paper's integral kernel on the fibre `p`. -/
def pKer (ν t : ℝ) (p k k' : SlabGrid n M) : ℂ := -(9/2)*pQ ν t p k k'

/-- A grid form with a multiplication and a kernel, with probability weights. -/
def gridForm (A : SlabGrid n M → ℂ) (B : SlabGrid n M → SlabGrid n M → ℂ) (g f : SlabGrid n M → ℂ) : ℂ :=
  (V:ℂ)⁻¹*∑ k,conj (g k)*(A k*f k)+(V:ℂ)⁻¹*∑ k,conj (g k)*((V:ℂ)⁻¹*∑ k',B k k'*f k')

theorem crossK_refl {ν : ℝ} (hν : 0<ν) (t : ℝ) (p k k' : SlabGrid n M) :
    conj (fibCrossK ν t (-p) (k-p) (k'-p))=
      sqSym ν t (k-k')*((gridFreq ν (p-k'):ℂ)⁻¹*(gridFreq ν k:ℂ)⁻¹)*(conj (eSym ν t (p-k'))*eSym ν t k)-
      sqSym ν t (k+k'-p)*((gridFreq ν (p-k'):ℂ)⁻¹*(gridFreq ν (p-k):ℂ)⁻¹)*
        (conj (eSym ν t (p-k'))*conj (eSym ν t (p-k)))-
      sqSym ν t (k+k'-p)*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν k:ℂ)⁻¹)*(eSym ν t k'*eSym ν t k)+
      sqSym ν t (k-k')*((gridFreq ν k':ℂ)⁻¹*(gridFreq ν (p-k):ℂ)⁻¹)*(eSym ν t k'*conj (eSym ν t (p-k))) := by
  have a1 : k-p-(k'-p)=k-k' := by abel
  have a2 : -p-(k-p)=-k := by abel
  have a3 : -p-(k-p)-(k'-p)=-(k+k'-p) := by abel
  have a4 : k-p-(-p-(k'-p))=k+k'-p := by abel
  have a5 : -p-(k'-p)=-k' := by abel
  have a6 : -p-(k-p)-(-p-(k'-p))=-(k-k') := by abel
  have a7 : k'-p=-(p-k') := by abel
  have a8 : k-p=-(p-k) := by abel
  unfold fibCrossK
  rw [a3,a6,a4,a1,a2,a5,a7,a8]
  simp only [sqSym_neg hν,gridFreq_neg,eSym_neg,map_add,map_sub,map_mul,sqSym_conj hν,inv_freq_conj,
    Complex.conj_conj]

theorem cross_sym {ν : ℝ} (hν : 0<ν) (t : ℝ) (p k k' : SlabGrid n M) :
    fibCrossK ν t p k k'+conj (fibCrossK ν t (-p) (k-p) (k'-p))=2*pQ ν t p k k' := by
  have b1 : p-k-k'=-(k+k'-p) := by abel
  have b2 : k-(p-k')=k+k'-p := by abel
  have b3 : p-k-(p-k')=-(k-k') := by abel
  rw [crossK_refl hν]
  unfold fibCrossK pQ
  rw [b1,b2,b3]
  simp only [sqSym_neg hν]
  ring

/-- **The compression on the fibre `p` is a multiplication plus an integral kernel.** -/
theorem comp_explicit {ν : ℝ} (hν : 0<ν) (t : ℝ) (p : SlabGrid n M) (g f : SlabGrid n M → ℂ) :
    compC ν t p g f=4*(V:ℂ)⁻¹*gridForm (pMul ν t p) (pKer ν t p) g f := by
  set S1 := ∑ k,gridCube205 ν t (p-k)*eSym ν t k*conj (g k)*f k
  set S2 := ∑ k,gridCube205 ν t k*conj (eSym ν t (p-k))*conj (g k)*f k
  set C1 := ∑ k,∑ k',fibCrossK ν t p k k'*conj (g k)*f k'
  set C2 := ∑ k,∑ k',conj (fibCrossK ν t (-p) (k-p) (k'-p))*conj (g k)*f k'
  have hM : conj (∑ k,gridCube205 ν t (-p-k)*eSym ν t k*conj (reflF p g k)*reflF p f k)=S2 := by
    rw [map_sum]
    simp only [S2]
    rw [← sum_shift p (fun k => gridCube205 ν t k*conj (eSym ν t (p-k))*conj (g k)*f k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have c1 : -p-j=-(j+p) := by abel
    have c2 : p-(j+p)=-j := by abel
    simp only [reflF,map_mul,Complex.conj_conj,c1,c2,gridCube_neg hν,gridCube_conj hν,eSym_neg]
  have hC : conj (fibCross ν t (-p) (reflF p g) (reflF p f))=C2 := by
    rw [cross_p,map_sum]
    simp only [C2]
    rw [← sum2_shift p (fun k k' => conj (fibCrossK ν t (-p) (k-p) (k'-p))*conj (g k)*f k')]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [reflF,map_mul,Complex.conj_conj,add_sub_cancel_right]
  have r1 : ∑ k,conj (g k)*(pMul ν t p k*f k)=3*(S1+S2) := by
    simp only [S1,S2,pMul]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have r2 : ∑ k,conj (g k)*((V:ℂ)⁻¹*∑ k',pKer ν t p k k'*f k')=-(9/4)*(V:ℂ)⁻¹*(C1+C2) := by
    simp only [C1,C2]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have := cross_sym hν t p k k'
    unfold pKer
    linear_combination ((9/4)*(V:ℂ)⁻¹*conj (g k)*f k')*this
  unfold compC fibreC gridForm
  rw [cross_p ν t p g f]
  simp only [map_add,map_mul,map_neg,map_inv₀,map_pow,map_ofNat,Complex.conj_ofReal,hM,hC,r1,r2]
  simp only [S1,S2,C1,C2]
  ring

/-! ## The fibre at total momentum zero -/

theorem eSym_add_conj (ν t : ℝ) (k : SlabGrid n M) :
    eSym ν t k+conj (eSym ν t k)=2*(Real.cos (t*gridFreq ν k):ℂ) := by
  rw [eSym_conj,eSym_eq]; ring

theorem pMul_zero {ν : ℝ} (hν : 0<ν) (t : ℝ) (k : SlabGrid n M) : pMul ν t 0 k=gMul ν t k := by
  unfold pMul gMul
  rw [zero_sub,gridCube_neg hν,eSym_neg]
  linear_combination (3*gridCube205 ν t k)*eSym_add_conj ν t k

theorem pKer_zero (ν t : ℝ) (k k' : SlabGrid n M) : pKer ν t 0 k k'=gKer ν t k k' := by
  unfold pKer pQ gKer
  have c1 := eSym_cos_sub ν t k' k
  have c2 := eSym_cos_add ν t k k'
  simp only [zero_sub,sub_zero,gridFreq_neg,eSym_neg]
  linear_combination (-(9/2)*sqSym ν t (k-k')*((gridFreq ν k:ℂ)⁻¹*(gridFreq ν k':ℂ)⁻¹))*c1-
    (-(9/2)*sqSym ν t (k+k')*((gridFreq ν k:ℂ)⁻¹*(gridFreq ν k':ℂ)⁻¹))*c2

/-- **At total momentum zero the compression is the zero-fibre form**, for all complex fibre
functions: the two exponentials of the multiplication combine to `2cos(tΩ)`. -/
theorem compC_zero {ν : ℝ} (hν : 0<ν) (t : ℝ) (g f : SlabGrid n M → ℂ) :
    compC ν t 0 g f=4*(V:ℂ)⁻¹*zeroGridForm ν t g f := by
  rw [comp_explicit hν]
  unfold gridForm zeroGridForm
  simp only [pMul_zero hν,pKer_zero]

end
end SlabHeat3D.EulerSum
