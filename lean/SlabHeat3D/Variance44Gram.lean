import SlabHeat3D.Mixed44Six
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Vol" => slabVolume n M

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "G" => gibbs n M ν 1 ε

def varianceCost44 (ν : ℝ) := Real.exp (rawGramExponent ν 1*((4:ℝ)+1)^2)

include p a s

theorem variance44_mean {k : ℕ} (hk : 0<k) (i : Fin k → J) :
    Integrable (rawAppell G i) G ∧ (∫ x,rawAppell G i x ∂G)=0 := by
  letI : NeZero k := ⟨hk.ne'⟩
  let v := hartreeProfile n M p zero_le_one a s
  have hv : ∀ i,0≤v i := fun i => ((physical_hartree_self_consistent p zero_le_one a s).1 i).1.le
  have h := static_appell_centered p zero_le_one a (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
    v hv (fun j x => energyChart 1 x (i j)) (fun _ => (energy_chart_linear_poly _ _).temperate)
    (Finset.univ_nonempty (α:=Fin k))
  unfold v at h
  rw [static_law_actual] at h
  exact h

theorem variance44_center {k : ℕ} (hk : 0<k) (K : ComplexSlots J k) :
    Integrable (energyAppellTensor 1 G K) G ∧ (∫ x,energyAppellTensor 1 G K x ∂G)=0 := by
  have f (i) : Integrable (fun x => (rawAppell G i x:ℂ)*K i) G := (variance44_mean p a s hk i (M:=M) (n:=n)).1.ofReal.mul_const (K i)
  change Integrable (fun x => ∑ i,(rawAppell G i x:ℂ)*K i) G ∧
    (∫ x,∑ i,(rawAppell G i x:ℂ)*K i ∂G)=0
  refine ⟨integrable_finset_sum _ (fun i _ => f i),?_⟩
  rw [integral_finset_sum _ (fun i _ => f i)]
  exact sum_eq_zero fun i _ => by
    rw [integral_mul_const,integral_complex_ofReal,(variance44_mean p a s hk i).2,
      Complex.ofReal_zero,zero_mul]

/-- Apply the crossing cumulant row and column estimates of R21 §2
after the internal pairs in (103) have been contracted. -/
theorem variance44_gram {k : ℕ} (hk : k≤4) (K : ComplexSlots J k) :
    testPower ν 1 ε (energyAppellTensor 1 G K)≤
      varianceCost44 ν*((Real.sqrt Vol)⁻¹*cLength K)^2 := by
  have g := raw_appell_rows_columns (α:=Fin k) (β:=Fin k) (n:=n) (M:=M)
    p zero_le_one a s (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
  rw [static_law_actual] at g
  have v := raw_gram_growth p zero_le_one
    (show Fintype.card (Fin k)+Fintype.card (Fin k)≤2*4 by simp; omega)
  have b : PairBound (fun i j : Fin k → J => (rawAppellGram G i j:ℂ)) (varianceCost44 ν) := by
    apply return_schur (Real.exp_pos _).le
    · intro i
      simp only [Complex.norm_real,Real.norm_eq_abs]
      exact (g.1 i).trans v
    · intro j
      simp only [Complex.norm_real,Real.norm_eq_abs]
      exact (g.2 j).trans v
  let f := energyAppellTensor 1 G K
  have t (i j : Fin k → J) : Integrable (fun x => rawAppell G i x*rawAppell G j x) G := by
    have e := (raw_appell_expansion p zero_le_one a s
      (show (1:ℝ) ∈ Set.Icc 0 1 by simp) i j).1
    rw [static_law_actual] at e
    exact e
  have w (i j) : Integrable (fun x => ((rawAppell G i x*rawAppell G j x:ℝ):ℂ)*
      (conj (K i)*K j)) G := (t i j).ofReal.mul_const (conj (K i)*K j)
  have e : (∫ x,conj (f x)*f x ∂G)=
      cPair (fun i j => (rawAppellGram G i j:ℂ)) (fun i => conj (K i)) K := by
    have u (x) : conj (f x)*f x=∑ i,∑ j,((rawAppell G i x*rawAppell G j x:ℝ):ℂ)*
        (conj (K i)*K j) := by
      change conj (∑ i,(rawAppell G i x:ℂ)*K i)*(∑ j,(rawAppell G j x:ℂ)*K j)=_
      rw [map_sum,sum_mul]
      simp only [mul_sum,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [u]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => w i j))]
    unfold cPair rawAppellGram
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => w i j)]
    exact sum_congr rfl fun j _ => by rw [integral_mul_const,integral_complex_ofReal]; ring
  have q := b (fun i => conj (K i)) K
  rw [show cLength (fun i => conj (K i))=cLength K by simp [cLength,cMass],←e] at q
  change slabPower G f≤_
  rw [←slabPair_self,slabPair,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos slab_volume_pos]
  refine (div_le_div_of_nonneg_right q slab_volume_pos.le).trans_eq ?_
  rw [mul_pow,inv_pow,Real.sq_sqrt slab_volume_pos.le]
  ring

end
end SlabHeat3D.EulerSum
