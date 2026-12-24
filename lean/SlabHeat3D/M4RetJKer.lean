import SlabHeat3D.M4RetJBridge

/-!
# M4: eq:dir-J, the readout symbol as the return kernel `\mathcal J(a)`

directional.tex, eq:dir-J with the symbol read on the velocity, `a_σ(k)=a(σk)`. For leg weights
`g_l(b,y)=a_l(±y)` (sign `b`), the readout symbol is the trilinear return kernel
`\mathrm{Re}\,\mathcal J(k)=∫a_0(q_1)a_1(q_2)a_2(q_3)\,dμ_k(q)` of le:dir-strict (`JS_retJ3`), and the
frozen readout summed over the triples of position factors is `\mathcal J` of the frozen symbol
`∑_rφ_r(x)A_r` (`retJ3_tri`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

open scoped Real ComplexConjugate
variable {ν : ℝ} (p : 0<ν)

/-- The trilinear return kernel `∫a_0(q_1)a_1(q_2)a_2(q_3)\,dμ_k(q)`. -/
def retJ3 {K : Type*} [MeasurableSpace K] (μ : K → Measure (K × K × K)) (a : Fin 3 → K → ℝ) (k : K) : ℝ :=
  ∫ q,a 0 q.1*a 1 q.2.1*a 2 q.2.2 ∂μ k

theorem retJ3_same {K : Type*} [MeasurableSpace K] (μ : K → Measure (K × K × K)) (a : K → ℝ) (k : K) :
    retJ3 μ (fun _ => a) k=retJ μ a k := rfl

/-- The signed reading `a(±y)`. -/
def sgnW (b : Bool) (y : SlabWave) : SlabWave := if b then y else -y

theorem JS_retJ3 {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G) (a : Fin 3 → SlabWave → ℝ)
    (ha : ∀ l b y,g l b y=a l (sgnW b y)) (k0 : SlabWave) : (JS ν g k0).re=retJ3 (retKernel p) a k0 := by
  have ca : ∀ l,Continuous (a l) := fun l => by
    have e : a l=g l true := funext fun y => by rw [ha]; rfl
    rw [e]; exact w.cont l true
  rw [JS_fib p w k0]
  set F : SlabWave × SlabWave × SlabWave → ℝ := fun q => a 0 q.1*a 1 q.2.1*a 2 q.2.2
  have cF : Continuous F := (((ca 0).comp continuous_fst).mul ((ca 1).comp continuous_snd.fst)).mul
    ((ca 2).comp continuous_snd.snd)
  have iF : ∀ m : Measure (SlabWave × SlabWave × SlabWave),IsFiniteMeasure m → Integrable F m := fun m _ =>
    cF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmap : ∀ (b1 b2 : Bool) (hb : ¬(b1=true ∧ b2=true)) (L : Inner2 → SlabWave × SlabWave × SlabWave),
      Continuous L → ∫ q,F q ∂(fibreMeasure p b1 b2 hb k0).map L=∫ x,F (L x) ∂fibreMeasure p b1 b2 hb k0 :=
    fun b1 b2 hb L hL => integral_map hL.aemeasurable cF.aestronglyMeasurable
  simp only [retJ3,retKernel]
  rw [integral_add_measure (iF _ inferInstance) (iF _ inferInstance),
    integral_add_measure (iF _ inferInstance) (iF _ inferInstance),
    hmap _ _ _ _ (legs1_cont k0),hmap _ _ _ _ (legs2_cont k0),hmap _ _ _ _ (legs3_cont k0)]
  simp only [fibInt,patH,ha,sgnW,F,legs1,legs2,legs3,if_true,Bool.false_eq_true,if_false]

/-- **Trilinearity of the readout**: `∑_{\vec r}φ_{r_0}φ_{r_1}φ_{r_2}\mathcal J(A_{r_0},A_{r_1},A_{r_2})=
\mathcal J(∑_rφ_rA_r)`. -/
theorem retJ3_tri {ι : Type} [Fintype ι] (μ : SlabWave → Measure (SlabWave × SlabWave × SlabWave))
    [∀ k,IsFiniteMeasure (μ k)] (c : ι → ℝ) (A : ι → SlabWave → ℝ) (cA : ∀ r,Continuous (A r)) (k : SlabWave) :
    ∑ r : Fin 3 → ι,c (r 0)*c (r 1)*c (r 2)*retJ3 μ (fun l => A (r l)) k=retJ μ (fun y => ∑ i,c i*A i y) k := by
  have cR : ∀ r : Fin 3 → ι,Continuous fun q : SlabWave × SlabWave × SlabWave =>
      A (r 0) q.1*A (r 1) q.2.1*A (r 2) q.2.2 := fun r =>
    (((cA (r 0)).comp continuous_fst).mul ((cA (r 1)).comp continuous_snd.fst)).mul ((cA (r 2)).comp continuous_snd.snd)
  have iR : ∀ r : Fin 3 → ι,Integrable (fun q : SlabWave × SlabWave × SlabWave =>
      c (r 0)*c (r 1)*c (r 2)*(A (r 0) q.1*A (r 1) q.2.1*A (r 2) q.2.2)) (μ k) := fun r =>
    (continuous_const.mul (cR r)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [retJ3,retJ]
  rw [Finset.sum_congr rfl fun r _ => (integral_const_mul (μ:=μ k) (c (r 0)*c (r 1)*c (r 2))
      (fun q : SlabWave × SlabWave × SlabWave => A (r 0) q.1*A (r 1) q.2.1*A (r 2) q.2.2)).symm,
    ← integral_finset_sum _ fun r _ => iR r]
  congr 1; funext q
  have e : ∀ x : Fin 3 → SlabWave,(∏ l : Fin 3,∑ i,c i*A i (x l))=
      ∑ r : Fin 3 → ι,∏ l : Fin 3,c (r l)*A (r l) (x l) := by
    intro x
    rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
  have h := e ![q.1,q.2.1,q.2.2]
  simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => by ring

end
end SlabHeat3D.EulerSum
