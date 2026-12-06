import SlabHeat3D.Near196Labels
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix I I ℝ

local notation "P" => Equiv.Perm (Fin (k+3))
local notation "Y" => ComplexSlots J (k+3)

def marked196 (B : Mat) (e : LegPair (k+3)) (K : Y) :=
  twoLegAction B⁻¹ e (fun v => ∑ h ∈ e.val,driftLeg B h K v)

def mixedReturn196 (B : Mat) (e : LegPair (k+3)) (b c : Bool) (K : Y) (v : Fin (k+3) → J) :=
  ∑ j,(lagRow44 B false j (v (pairLayout e (.inl 0))):ℂ)*
    lagRow44 B false j (v (pairLayout e (.inl 1)))*
      sameSiteRead B⁻¹ e b c K (v ∘ restLegs e,j)

theorem signed_pair196 (e : LegPair (k+3)) (K : Y) :
    marked196 U e K= -mixedReturn196 U e true false K-mixedReturn196 U e false true K := by
  funext v
  have t : marked196 U e K=mixedReturn196 U e false false
      (fun w => ∑ h ∈ e.val,driftLeg U h K w) := by
    unfold marked196
    generalize (fun w => ∑ h ∈ e.val,driftLeg U h K w)=D
    funext x
    simp only [twoLegAction,twoLegKernel,mixedReturn196,lagRow44,sameSiteRead,
      siteReadingRow,Bool.false_eq_true,↓reduceIte,Complex.ofReal_sum,Complex.ofReal_mul,
      sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
    rfl
  rw [t]
  simp only [mixedReturn196,selected_site_identity p zero_le_one a s,Pi.neg_apply,Pi.sub_apply,
    mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib]

def propagated196 (B : Mat) (t : ℝ) (K : ComplexSlots J (k+1)) (b c : Bool) :=
  contact196 B (freshMatrix192 B t b) (freshMatrix192 B t c) (Matrix.of (initialReading B t))
    (fun i => propagateSlots B t (complexMomentumSlice K i))

/-- Each mixed read of two newest legs gives exactly the ordered contact,
up to a permutation independent of the site, time and remaining slots. -/
theorem mixed_pair196 (B : Mat) (t : ℝ) (K : ComplexSlots J (k+1)) (σ : P)
    (e : LegPair (k+3)) (h : latest196 σ e) :
    ∃ τ : P,∀ b c,mixedReturn196 B e b c
      (propagateSlots B t (rawRise B⁻¹ K) ∘ slotPerm σ)=propagated196 B t K b c ∘ slotPerm τ := by
  obtain ⟨τ,w⟩ := labels196 (n:=n) (M:=M) σ e h
  refine ⟨τ,fun b c => ?_⟩
  funext v
  obtain ⟨u,z,r⟩ := w v
  simp only [mixedReturn196,read_two_coordinates,Function.comp_apply,propagated196,contact196,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  simp only [rawRise,propagate_sum,Finset.sum_apply,attachThree,propagate_attach]
  have eq (i : I) (x y : J) := r x y (initialReading B t i)
    (propagateSlots B t (complexMomentumSlice K i))
  simp only [attachThree,initialReading] at eq
  simp_rw [eq]
  simp only [mul_sum]
  simp_rw [sum_comm (s:=univ (α:=J)) (t:=univ (α:=I))]
  apply sum_congr rfl
  intro i _
  simp only [freshMatrix192,newLegEntry,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
    Matrix.of_apply,attachLeg,u,z,initialReading,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem marked_pair196 (t : ℝ) (K : ComplexSlots J (k+1)) (σ : P)
    (e : LegPair (k+3)) (h : latest196 σ e) :
    ∃ τ : P,marked196 U e (propagateSlots U t (rawRise U⁻¹ K) ∘ slotPerm σ)=
      -(propagated196 U t K true false ∘ slotPerm τ)-
        (propagated196 U t K false true ∘ slotPerm τ) := by
  obtain ⟨τ,w⟩ := mixed_pair196 U t K σ e h
  exact ⟨τ,by rw [signed_pair196 p a s,w,w]⟩

end
end SlabHeat3D.EulerSum
