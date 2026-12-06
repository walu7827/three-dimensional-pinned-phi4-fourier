import SlabHeat3D.Return44ApproxGraph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

local notation "Tensor" => ComplexSlots J 4

def flip44 : (Fin 4 → J) ≃ (Fin 4 → J) :=
  Equiv.arrowCongr (Equiv.refl _) packetMirror

omit [NeZero M] in
theorem flip44_twice (b : Fin 4 → J) : flip44 (flip44 b)=b :=
  funext fun j => packet_mirror_twice (b j)

def odd44 (D : Tensor) := (1/2:ℂ) • (D-D ∘ flip44)

omit [NeZero M] in
theorem odd44_flip (D : Tensor) (b : Fin 4 → J) : odd44 D (flip44 b)= -odd44 D b := by
  simp only [odd44,Pi.smul_apply,Pi.sub_apply,Function.comp_apply,flip44_twice,smul_eq_mul]
  ring

theorem odd44_gap {D : Tensor} (a : ∀ b,D (flip44 b)= -D b) (F : Tensor) :
    cLength (D-odd44 F)≤cLength (D-F) := by
  have e : D-odd44 F=odd44 (D-F) := by
    funext b
    simp only [odd44,Pi.smul_apply,Pi.sub_apply,Function.comp_apply,a,smul_eq_mul]
    ring
  have d : cLength ((D-F) ∘ flip44)=cLength (D-F) :=
    congrArg Real.sqrt (flip44.sum_comp (fun j => ‖(D-F) j‖^2))
  rw [e,odd44,coeff_smul]
  refine (mul_le_mul_of_nonneg_left (coeff_sub _ _) (norm_nonneg _)).trans_eq ?_
  rw [d]
  norm_num
  ring

theorem physical44_chart_mirror (x : Ph) (a : J) :
    energyChart 1 (slabReflection x) a=energyChart 1 x (packetMirror a) := by
  cases a <;> simp [energyChart,slabReflection,packetMirror]

theorem physical44_test_mirror (D : Tensor) (x : Ph) :
    energyAppellTensor 1 H D (slabReflection x)=energyAppellTensor 1 H (D ∘ flip44) x := by
  have e (b : Fin 4 → J) :
      energyAppell 1 H b (slabReflection x)=energyAppell 1 H (flip44 b) x := by
    let f := fun i y => energyChart 1 y (b i)
    let g := fun i y => energyChart 1 y (flip44 b i)
    have h (i) (y : Ph) : f i (slabReflection y)=g i y := physical44_chart_mirror _ _
    have m : labelMoment H f=labelMoment H g := by
      funext s
      have t := (mirror_reference (n:=n) (M:=M) hν he hs).hasLaw.integral_comp
        (linear_label_growth (fun i => energyLeg 1 (b i)) s).1.continuous.aestronglyMeasurable
      change (∫ y,∏ i ∈ s,f i (slabReflection y) ∂H)=labelMoment H f s at t
      simp_rw [h] at t
      exact t.symm
    change appellCoefficient H f univ (slabReflection x)=appellCoefficient H g univ x
    simp only [appellCoefficient,subsetProduct,m,labelProduct,h]
  rw [energyAppellTensor,energyAppellTensor,←(flip44 (n:=n) (M:=M)).sum_comp]
  simp only [e,flip44_twice,Function.comp_apply]

theorem cov44_mirror (l : S) (b : J) :
    cov44 U (mirrorSite l) (packetMirror b)=cov44 U l b := by
  have h (t : Bool) (i : S) (x : Ph) : siteField t i (slabReflection x)=siteField t (mirrorSite i) x := by
    cases t <;> exact physical44_chart_mirror _ _
  have e (t : Bool) (i : S) :
      siteMoment H t false (mirrorSite i) (mirrorSite l)=siteMoment H t false i l := by
    have m := (mirror_reference (n:=n) (M:=M) hν he hs).hasLaw.integral_comp
      (((energyLeg (1 : Root) (if t then .inr i else .inl i)).hasTemperateGrowth.mul
        (energyLeg 1 (.inl l)).hasTemperateGrowth).1.continuous.aestronglyMeasurable)
    change (∫ x,siteField t i (slabReflection x)*siteField false l (slabReflection x) ∂H)=
      siteMoment H t false i l at m
    simp_rw [h] at m
    exact m
  cases b <;> simp [cov44,packetMirror,e]

def sign44 (j : Fin 4) : ℂ := if j=3 then -1 else 1

theorem native44_mirror {A : Quad} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) (j : Fin 4) (i : S) (b : J) :
    native44 U A t j (mirrorSite i) (packetMirror b)=sign44 j*native44 U A t j i b := by
  have c (a : J) : complexChart U (packetMirror a) (packetMirror b)=complexChart U a b := by
    have h (r s : S) : U (mirrorSite r) (mirrorSite s)=U r s :=
      congrFun (congrFun (energy_root_mirror hν zero_le_one he hs) r) s
    cases a <;> cases b <;> simp [complexChart,chartEntry,packetMirror,h]
  have d (a : J) : fourLabelRows U A t (mirrorSite i) j (packetMirror a)=
      sign44 j*fourLabelRows U A t i j a := by
    have p := polar_flow_mirror hν he hs t i a
    simp only [return_site_row] at p
    fin_cases j <;> norm_num [sign44,fourLabelRows,p,polar_momentum_mirror hν he hs odd] <;>
      intro h <;> exfalso <;> revert h <;> decide
  rw [native44,Matrix.vecMul,dotProduct,←packetMirror.sum_comp,native44,Matrix.vecMul,dotProduct,mul_sum]
  simp only [c,d,mul_assoc]

theorem sign44_product (v : Fin 4) (w : Fin 3) :
    sign44 v*(sign44 (pairedTail v w)*(sign44 (pairedTail v (pairedTail w 0))*
      sign44 (pairedTail v (pairedTail w 1))))= -1 := by
  have a : (∏ j,sign44 j)= -1 := by
    rw [Fin.prod_univ_four]
    change (1:ℂ)*1*1*(-1)= -1
    ring
  rw [prod_occurrence v,prod_occurrence w,Fin.prod_univ_two] at a
  exact a

/-- Only the last old row changes sign. It may occur on either
edge or either open leg. Both sums are reflected together. -/
theorem slots44_mirror {A : Quad} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) (b : Fin 4 → J) : slots44 U A t 1 (flip44 b)= -slots44 U A t 1 b := by
  let R := native44 U A t
  have e (j i l) : rowJoin (R j) (cov44 U) (mirrorSite i) (mirrorSite l)=
      sign44 j*rowJoin (R j) (cov44 U) i l := by
    rw [rowJoin,←packetMirror.sum_comp,rowJoin,mul_sum]
    simp only [R,native44_mirror hν he hs odd,cov44_mirror hν he hs,mul_assoc]
  have p (l : S) (j : J) : pos44 (mirrorSite l) (packetMirror j)=pos44 l j := by
    change (if packetMirror (.inl l)=packetMirror j then (1:ℂ) else 0)=_
    simp only [pos44,packetMirror.injective.eq_iff]
  have a (v w) : term44 R (cov44 U) v w (flip44 b)= -term44 R (cov44 U) v w b := by
    rw [term44,block44_entry,term44,block44_entry,←mirrorSite.sum_comp,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [←mirrorSite.sum_comp,←sum_neg_distrib]
    apply sum_congr rfl
    intro l _
    have d (j) := native44_mirror hν he hs odd t j i
    change ∀ j a,R j (mirrorSite i) (packetMirror a)=sign44 j*R j i a at d
    have m (j) : R j (mirrorSite i) (.inr (mirrorSite l))=sign44 j*R j i (.inr l) :=
      d j (.inr l)
    have f (j) : flip44 b j=packetMirror (b j) := rfl
    simp only [edge44,returnMomentum,m,e,f,p,d]
    rw [←neg_one_mul,←sign44_product v w]
    ring
  rw [physical44_exact hν he hs]
  change physical44 R (cov44 U) (flip44 b)= -physical44 R (cov44 U) b
  simp only [physical44,Pi.smul_apply,smul_eq_mul,sum_apply,a,sum_neg_distrib,mul_neg]

end
end SlabHeat3D.EulerSum
