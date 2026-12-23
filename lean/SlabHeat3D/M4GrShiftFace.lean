import SlabHeat3D.M4PeriodicLocality
import SlabHeat3D.M4GrLayerFree

/-!
# M4, le:gr-shift: the open and periodic square roots differ only at the faces

growing.tex, le:gr-shift: "Between the bare open slab and the periodic lattice
only the cut bonds, the free-end diagonal and the friction differ, all at the
faces. The difference of the positive square roots of the stiffness has a kernel
decaying exponentially in the sum of the depths and transversely."

The bare open stiffness `K₀` (self-consistent Hartree matrix at `ε=0`) and the
bare periodic one `K_per` differ by the closing springs `-cᵀc`, supported on the
pairs of face sites with one transverse coordinate. The paper bounds the kernel
of `√K₀-√K_per` through a fixed contour and the resolvent identity; here, as for
le:decay (`roots_decay215`), the same bound is obtained by the polynomial
approximation of `√x` on the common spectral interval: `K₀^k-K_per^k` vanishes
at `(x,y)` unless some path of `k-1` steps passes from `x` to a face and from the
face to `y` (`pow_diff_support`), and such a path is at least as long as the sum
of the depths and as the transverse distance. Hence
`|(√K₀-√K_per)(x,y)|≤Lq^{⌊(d(x)+d(y)+|x_⊥-y_⊥|)/2⌋}` uniformly in `n,M`.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section generic
variable {X : Type} [Fintype X] [DecidableEq X]

theorem stepRange_pow {d : X → X → ℕ} (h0 : ∀ i,d i i=0) (htri : ∀ i j k,d i k ≤ d i j+d j k)
    {A : Matrix X X ℝ} (hA : stepRange d 1 A) (k : ℕ) : stepRange d k (A^k) := by
  induction k with
  | zero =>
    intro i j far
    have ne : i≠j := by rintro rfl; simp [h0] at far
    rw [pow_zero,one_apply_ne ne]
  | succ k ih =>
    rw [pow_succ]
    exact stepRange_mul htri ih hA

/-- **Where `A^k-B^k` lives**: a nonzero entry needs a nonzero entry of `A-B`
reached by `A`-steps from the row and left by `B`-steps to the column, `k-1`
steps in all. -/
theorem pow_diff_support {a b : X → X → ℕ} (a0 : ∀ i,a i i=0) (atri : ∀ i j k,a i k ≤ a i j+a j k)
    (b0 : ∀ i,b i i=0) (btri : ∀ i j k,b i k ≤ b i j+b j k)
    {A B : Matrix X X ℝ} (hA : stepRange a 1 A) (hB : stepRange b 1 B) (k : ℕ) :
    ∀ x y,(A^k-B^k) x y ≠ 0 → ∃ u v,(A-B) u v ≠ 0 ∧ a x u+b v y+1 ≤ k := by
  induction k with
  | zero => intro x y h; simp at h
  | succ k ih =>
    intro x y h
    have e : A^(k+1)-B^(k+1)=A^k*(A-B)+(A^k-B^k)*B := by
      rw [pow_succ,pow_succ,mul_sub,sub_mul]; abel
    rw [e,add_apply,mul_apply,mul_apply] at h
    by_cases h1 : ∑ w,(A^k) x w*(A-B) w y ≠ 0
    · obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hk : (A^k) x w ≠ 0 := left_ne_zero_of_mul hw
      have hd : (A-B) w y ≠ 0 := right_ne_zero_of_mul hw
      have := stepRange_pow a0 atri hA k x w
      refine ⟨w,y,hd,?_⟩
      rw [b0]
      by_contra c
      exact hk (this (by omega))
    · push_neg at h1
      rw [h1,zero_add] at h
      obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hk : (A^k-B^k) x w ≠ 0 := left_ne_zero_of_mul hw
      have hb : B w y ≠ 0 := right_ne_zero_of_mul hw
      obtain ⟨u,v,huv,hl⟩ := ih x w hk
      have hwy : b w y ≤ 1 := by
        by_contra c; exact hb (hB w y (by omega))
      have := btri v w y
      exact ⟨u,v,huv,by omega⟩

theorem aeval_diff_zero {a b : X → X → ℕ} (a0 : ∀ i,a i i=0) (atri : ∀ i j k,a i k ≤ a i j+a j k)
    (b0 : ∀ i,b i i=0) (btri : ∀ i j k,b i k ≤ b i j+b j k)
    {A B : Matrix X X ℝ} (hA : stepRange a 1 A) (hB : stepRange b 1 B) (P : Polynomial ℝ) (x y : X)
    (hfar : ∀ u v,(A-B) u v ≠ 0 → P.natDegree ≤ a x u+b v y) :
    (Polynomial.aeval A P-Polynomial.aeval B P) x y=0 := by
  rw [Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range,← sum_sub_distrib,Matrix.sum_apply]
  refine sum_eq_zero fun k hk => ?_
  have lt := mem_range.mp hk
  rw [← smul_sub,Matrix.smul_apply]
  by_cases h : (A^k-B^k) x y=0
  · rw [h,smul_zero]
  · obtain ⟨u,v,huv,hl⟩ := pow_diff_support a0 atri b0 btri hA hB k x y h
    have := hfar u v huv
    omega

/-- **Spectral functions of two one-step matrices agree away from their
difference**, with constants depending only on the spectral interval. -/
theorem cfc_diff_entry {u v : ℝ} (hu : 0<u) (hv : 0 ≤ v) (β : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc u v)) (e : ∀ x : ℝ,0<x → f x=x^β) :
    ∃ q ∈ Ioo (0:ℝ) 1,∃ L>0,∀ (X : Type) [Fintype X] [DecidableEq X] (a b : X → X → ℕ),
      (∀ i,a i i=0) → (∀ i j k,a i k ≤ a i j+a j k) → (∀ i,b i i=0) → (∀ i j k,b i k ≤ b i j+b j k) →
      ∀ A B : Matrix X X ℝ,IsSelfAdjoint A → IsSelfAdjoint B → stepRange a 1 A → stepRange b 1 B →
      spectrum ℝ A ⊆ Icc u v → spectrum ℝ B ⊆ Icc u v → ∀ (x y : X) (r : ℕ),
      (∀ u' v',(A-B) u' v' ≠ 0 → r ≤ a x u'+b v' y) → |(cfc f A-cfc f B) x y| ≤ 2*L*q^r := by
  obtain ⟨q,hq,L,lp,approx⟩ := series215 hu hv β
  refine ⟨q,hq,L,lp,?_⟩
  intro X _ _ a b a0 atri b0 btri A B HA HB hA hB sA sB x y r hfar
  obtain ⟨P,deg,err⟩ := approx r
  have dp := mul_pos lp (pow_pos hq.1 r)
  have z : (Polynomial.aeval A P-Polynomial.aeval B P) x y=0 := by
    rcases deg with rfl|dg
    · simp
    · exact aeval_diff_zero a0 atri b0 btri hA hB P x y fun u' v' h => (hfar u' v' h).trans' dg.le
  have w (C : Matrix X X ℝ) (HC : IsSelfAdjoint C) (sC : spectrum ℝ C ⊆ Icc u v) :
      |(cfc f C-Polynomial.aeval C P) x y| ≤ L*q^r := by
    have : ‖cfc f C-Polynomial.aeval C P‖≤L*q^r := by
      rw [←cfc_polynomial P _ HC,←cfc_sub _ _ _ (hf.mono sC) P.continuous.continuousOn]
      refine cfc_norm_le HC _ ((hf.mono sC).sub P.continuous.continuousOn) dp fun t ht => ?_
      rw [e t (hu.trans_le (sC ht).1)]
      exact err t (sC ht)
    exact entry192 dp.le (array192 this) x y
  have wa := w A HA sA
  have wb := w B HB sB
  have split : (cfc f A-cfc f B) x y=(cfc f A-Polynomial.aeval A P) x y-(cfc f B-Polynomial.aeval B P) x y+
      (Polynomial.aeval A P-Polynomial.aeval B P) x y := by
    simp only [sub_apply]; ring
  rw [split,z,add_zero]
  calc _ ≤ |(cfc f A-Polynomial.aeval A P) x y|+|(cfc f B-Polynomial.aeval B P) x y| := abs_sub _ _
    _ ≤ _ := by linarith

end generic

section slab
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- The depth of a site below the nearer face. -/
def faceDepth (x : I) : ℕ := min x.1.val (n-x.1.val)

/-- The transverse (torus) distance of two sites. -/
def trd (x y : I) : ℕ := (y.2.1-x.2.1).valMinAbs.natAbs+(y.2.2-x.2.2).valMinAbs.natAbs

/-- The face distance of a pair: depths plus transverse distance. -/
def faceDist (x y : I) : ℕ := faceDepth x+faceDepth y+trd x y

theorem closing_entry_ne {u v : I} (h : (closingIncidenceᵀ*closingIncidence : Matrix I I ℝ) u v ≠ 0) :
    ∃ a : Face M,(u=left a ∨ u=right a) ∧ (v=left a ∨ v=right a) := by
  rw [mul_apply] at h
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul ha
  have h2 := right_ne_zero_of_mul ha
  simp only [transpose_apply,closingIncidence,Pi.sub_apply,Pi.single_apply] at h1 h2
  refine ⟨a,?_,?_⟩
  · by_contra c; push_neg at c; simp [c.1,c.2] at h1
  · by_contra c; push_neg at c; simp [c.1,c.2] at h2

theorem free_minus_periodic {ν : ℝ} (hν : 0<ν) :
    physicalHartree n M hν zero_le_one le_rfl (zero_stiff hν)-barePeriodic ν n M=
      -(closingIncidenceᵀ*closingIncidence) := by
  unfold physicalHartree barePeriodic torusHartree
  have : hartreeMatrix ν 1 0 (hartreeProfile n M hν zero_le_one le_rfl (zero_stiff hν))=
      hartreeMatrix ν 1 0 (0 : Field n M) := by
    unfold hartreeMatrix; simp
  rw [this,one_smul]; abel

theorem face_val {a : Face M} {u : I} (h : u=left a ∨ u=right a) : u.1.val=0 ∨ u.1.val=n := by
  rcases h with rfl|rfl
  · left; rfl
  · right; simp [right]

theorem slab_steps_face {a : Face M} {x u : I} (h : u=left a ∨ u=right a) :
    faceDepth x+((u.2.1-x.2.1).valMinAbs.natAbs+(u.2.2-x.2.2).valMinAbs.natAbs) ≤ slabSteps x u := by
  have hv := face_val h
  have hx := x.1.isLt
  unfold faceDepth slabSteps
  rcases hv with e|e <;> rw [e] <;> omega

theorem vm_fin_face (y c : Fin (n+1)) (hc : c.val=0 ∨ c.val=n) :
    min y.val (n-y.val) ≤ (zN (y-c)).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  have hy := y.isLt
  change min y.val (n-y.val) ≤ min (y-c).val (n+1-(y-c).val)
  rw [Fin.sub_def]
  simp only
  rcases hc with e|e <;> rw [e]
  · have : (n+1-0+y.val)%(n+1)=y.val := by
      rw [Nat.sub_zero,Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt hy]
    rw [this]; omega
  · rw [show n+1-n+y.val=y.val+1 by omega]
    by_cases hn : y.val=n
    · rw [hn,Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem torus_steps_face {a : Face M} {v y : I} (h : v=left a ∨ v=right a) :
    faceDepth y+((y.2.1-v.2.1).valMinAbs.natAbs+(y.2.2-v.2.2).valMinAbs.natAbs) ≤ torusSteps v y := by
  have hv := face_val h
  unfold torusSteps tnorm faceDepth
  have := vm_fin_face y.1 v.1 hv
  simp only [Prod.fst_sub,Prod.snd_sub]
  omega

theorem trd_split {x y : I} {u v : I} (h : u.2=v.2) :
    trd x y ≤ ((u.2.1-x.2.1).valMinAbs.natAbs+(u.2.2-x.2.2).valMinAbs.natAbs)+
      ((y.2.1-v.2.1).valMinAbs.natAbs+(y.2.2-v.2.2).valMinAbs.natAbs) := by
  have e (a b c : ZMod M) : (c-a).valMinAbs.natAbs≤(b-a).valMinAbs.natAbs+(c-b).valMinAbs.natAbs := by
    rw [show c-a=(b-a)+(c-b) by abel]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  have h1 : u.2.1=v.2.1 := by rw [h]
  have h2 : u.2.2=v.2.2 := by rw [h]
  have a1 := e x.2.1 u.2.1 y.2.1
  have a2 := e x.2.2 u.2.2 y.2.2
  rw [h1] at a1; rw [h2] at a2
  unfold trd
  rw [h1,h2]
  omega

/-- **le:gr-shift, the face localization of the root difference**: for the bare
open root `U₀=√K₀` and the bare periodic root `√K_per`,
`|(U₀-√K_per)(x,y)|≤Lq^{⌊(d(x)+d(y)+|x_⊥-y_⊥|)/2⌋}`, uniformly in `n,M`. -/
theorem face_root_decay {ν : ℝ} (hν : 0<ν) :
    ∃ q ∈ Ioo (0:ℝ) 1,∃ L>0,∀ (n M : ℕ) [NeZero M] (x y : Site n M),
      |(freeRoot n M hν-bareRoot ν n M) x y| ≤ L*q^(faceDist x y/2) := by
  have hv : ν^2+12 ≤ forwardCost ν 1^2 := by
    unfold forwardCost; nlinarith [sq_nonneg ν]
  obtain ⟨q,hq,L,lp,h⟩ := cfc_diff_entry (sq_pos_of_pos hν) (sq_nonneg (forwardCost ν 1)) (1/2)
    Real.sqrt Real.continuous_sqrt.continuousOn (fun x _ => Real.sqrt_eq_rpow x)
  refine ⟨q,hq,2*L,by positivity,?_⟩
  intro n M _ x y
  have hK := physical_Hartree_posDef (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have hP := bare_periodic_positive (n:=n) (M:=M) hν
  have e1 : freeRoot n M hν=cfc Real.sqrt (physicalHartree n M hν zero_le_one le_rfl (zero_stiff hν)) := by
    unfold freeRoot hartreeEnergyRoot
    rw [CFC.sqrt_eq_real_sqrt _ hK.posSemidef.nonneg,cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]
  have e2 : bareRoot ν n M=cfc Real.sqrt (barePeriodic ν n M) := by
    unfold bareRoot; rw [CFC.sqrt_eq_real_sqrt _ hP.posSemidef.nonneg,cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]
  rw [e1,e2]
  refine h (Site n M) slabSteps torusSteps slab_steps_self slab_steps_triangle torusSteps_self torusSteps_tri
    _ _ hK.isHermitian.isSelfAdjoint hP.isHermitian.isSelfAdjoint
    (fun i j far => stiffness_bond_support i j far) (bare_periodic_support ν)
    (spectrum192 hν le_rfl (zero_stiff hν))
    ((bare_periodic_spectrum hν).trans (Icc_subset_Icc le_rfl hv)) x y _ ?_
  intro u v huv
  rw [free_minus_periodic hν,neg_apply,neg_ne_zero] at huv
  obtain ⟨a,hu,hw⟩ := closing_entry_ne huv
  have huv2 : u.2=v.2 := by
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> rfl
  have s1 := slab_steps_face (x:=x) hu
  have s2 := torus_steps_face (y:=y) hw
  have s3 := trd_split (x:=x) (y:=y) huv2
  unfold faceDist
  omega

end slab

end

end SlabHeat3D.EulerSum
