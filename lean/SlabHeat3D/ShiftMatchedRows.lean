import SlabHeat3D.PolynomialBlocks
import SlabHeat3D.FrozenEntry
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open scoped Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "S" => (fun n => Site n (m n))

/-- Entrywise multiplication requires equal displacements modulo the
actual board. Keep every such coincidence until the size limit. -/
def matchedRow (hm : Tendsto m atTop atTop) (s t : RowTerm) : RowTerm where
  step := s.step
  freq := s.freq+t.freq
  weight := fun n => if wrapStep n (m n) s.step=wrapStep n (m n) t.step then
    s.weight n*t.weight n else 0
  limit := if s.step=t.step then s.limit*t.limit else 0
  tends := by
    by_cases e : s.step=t.step
    · simpa only [e,if_true] using s.tends.mul t.tends
    rw [if_neg e]
    apply tendsto_const_nhds.congr'
    filter_upwards [wrap_separates hm s.step t.step] with n h
    exact (if_neg (mt h.mp e)).symm

theorem matched_entry (hm : Tendsto m atTop atTop) (s t : RowTerm) (n : ℕ) (a b : S n) :
    rowEntry (matchedRow hm s t) a b=rowEntry s a b*rowEntry t a b := by
  by_cases e : b=a+wrapStep n (m n) s.step
  · subst b
    simp only [rowEntry,matchedRow,if_true,add_right_inj,fourier_add]
    split <;> ring
  · simp [rowEntry,matchedRow,e]

/-- The same slow position is used on both factors. -/
def matchedSymbol (f g : PacketPoint → ℂ) (x : PacketPoint) :=
  ∫ k : SlabWave,f (x.1,k)*g (x.1,x.2-k) ∂waveLaw

theorem matched_symbol_term (hm : Tendsto m atTop atTop) (s t : RowTerm) (x : PacketPoint) :
    matchedSymbol (rowSymbol s) (rowSymbol t) x=rowSymbol (matchedRow hm s t) x := by
  have ch (p : ℤ) (a b : WaveCircle) : fourier p (a+b)=fourier p a*fourier p b := by
    simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]
  have e (k : SlabWave) : stepWave t.step (x.2-k)=stepWave t.step x.2*conj (stepWave t.step k) := by
    simp [stepWave,sub_eq_add_neg,ch]
    ring
  have b (k : SlabWave) : rowSymbol s (x.1,k)*rowSymbol t (x.1,x.2-k)=
      (rowValue s x.1*rowValue t x.1*stepWave t.step x.2)*
        (stepWave s.step k*conj (stepWave t.step k)) := by
    simp only [rowSymbol,e]
    ring
  unfold matchedSymbol
  simp_rw [b]
  rw [integral_const_mul,step_match]
  simp only [rowValue,rowSymbol,matchedRow,fourier_add]
  split
  next h => rw [h]; ring
  next => ring

theorem rows_matched (hm : Tendsto m atTop atTop) {A B : ∀ n,S n → S n → ℂ} {f g : PacketPoint → ℂ}
    (a : HasRows A f) (b : HasRows B g) :
    HasRows (fun n x y => A n x y*B n x y) (matchedSymbol f g) := by
  obtain ⟨ι,fi,T,h,k⟩ := a
  obtain ⟨κ,fk,U,r,s⟩ := b
  letI := fi
  letI := fk
  refine ⟨ι × κ,inferInstance,fun i => matchedRow hm (T i.1) (U i.2),?_,?_⟩
  · intro n x y
    simp only [Fintype.sum_prod_type,h,r,sum_mul_sum,matched_entry]
  · intro x
    have c (i j) : Integrable (fun k : SlabWave =>
        rowSymbol (T i) (x.1,k)*rowSymbol (U j) (x.1,x.2-k)) waveLaw := by
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold rowSymbol rowValue stepWave
      fun_prop
    simp only [matchedSymbol,k,s,sum_mul_sum,Fintype.sum_prod_type]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => c i j))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => c i j)]
    exact sum_congr rfl fun j _ => matched_symbol_term hm _ _ _

end
end SlabHeat3D
