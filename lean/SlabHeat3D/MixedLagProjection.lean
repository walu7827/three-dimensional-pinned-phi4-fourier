import SlabHeat3D.Return44FixedWindow
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
variable {R : ℝ}

open Matrix
variable {ι α : Type*} [Fintype α]

def mixedLag (B : Root) (s t : ℝ) (a b : J → ℝ) :=
  if s≤t then a ⬝ᵥ oneCoefficientFlow B (t-s) b else b ⬝ᵥ oneCoefficientFlow B (s-t) a

theorem mixed_forward (B : Root) {s t : ℝ} (h : s≤t) (a b : J → ℝ) :
    mixedLag B s t a b=a ⬝ᵥ oneCoefficientFlow B (t-s) b := if_pos h

theorem mixed_swap (B : Root) (s t : ℝ) (a b : J → ℝ) :
    mixedLag B s t a b=mixedLag B t s b a := by
  rcases lt_trichotomy s t with h|h|h
  · simp [mixedLag,h.le,not_le.mpr h]
  · subst t
    simp [mixedLag,oneCoefficientFlow,dotProduct_comm]
  · simp [mixedLag,h.le,not_le.mpr h]

theorem mixed_flow_cont (B : Root) (a : J → ℝ) : Continuous (fun s => oneCoefficientFlow B s a) :=
  continuous_iff_continuousAt.mpr fun t => (one_coefficient_flow_derivative B a t).continuousAt

theorem mixed_cont (B : Root) (a b : J → ℝ) :
    Continuous (fun z : ℝ × ℝ => mixedLag B z.1 z.2 a b) := by
  have u := mixed_flow_cont B a
  have v := mixed_flow_cont B b
  apply Continuous.if_le _ _ continuous_fst continuous_snd
  · intro z e
    simp [e,oneCoefficientFlow,dotProduct_comm]
  · unfold dotProduct
    fun_prop
  · unfold dotProduct
    fun_prop

def mixedMatrix (V : Root) (t : ι → ℝ) (i : ι → J → ℝ) : Matrix ι ι ℝ :=
  fun a b => mixedLag V (t a) (t b) (i a) (i b)

def mixedForm (V : Root) (t : ι → ℝ) (i : ι → J → ℝ) (x : ι → ℝ) (s : Finset ι) :=
  ∑ a ∈ s, ∑ b ∈ s, x a*(mixedMatrix V t i a b*x b)

def mixedVector (V : Root) (t : ι → ℝ) (i : ι → J → ℝ) (x : ι → ℝ) (s : Finset ι) (u : ℝ) :=
  ∑ a ∈ s, x a • oneCoefficientFlow V (t a-u) (i a)

theorem mixed_move (V : Root) (t : ι → ℝ) (i : ι → J → ℝ) (x : ι → ℝ)
    (s : Finset ι) (u v : ℝ) :
    mixedVector V t i x s u=oneCoefficientFlow V (v-u) (mixedVector V t i x s v) := by
  unfold mixedVector
  rw [map_sum]
  apply sum_congr rfl
  intro a _
  rw [map_smul,←coefficient_add,show v-u+(t a-v)=t a-u by ring]

theorem mixed_insert [DecidableEq ι] (V : Root) (t : ι → ℝ) (i : ι → J → ℝ) (x : ι → ℝ)
    {a : ι} {s : Finset ι} (h : a ∉ s) (m : ∀ b ∈ s, t a≤t b) :
    mixedForm V t i x (insert a s)-legMass (mixedVector V t i x (insert a s) (t a))=
      mixedForm V t i x s-legMass (mixedVector V t i x s (t a)) := by
  let v := x a • i a
  let w := mixedVector V t i x s (t a)
  have k : v ⬝ᵥ w=∑ b ∈ s, x a*(mixedMatrix V t i a b*x b) := by
    unfold w mixedVector
    rw [dotProduct_sum]
    apply sum_congr rfl
    intro b hb
    unfold v mixedMatrix
    rw [mixed_forward V (m b hb),smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      mul_comm (x b)]
  have j : v ⬝ᵥ v=x a*(mixedMatrix V t i a a*x a) := by
    unfold v mixedMatrix
    rw [mixed_forward V le_rfl,sub_self,oneCoefficientFlow,zero_smul,NormedSpace.exp_zero,
      ContinuousLinearMap.one_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  have r : (∑ b ∈ s, x b*(mixedMatrix V t i b a*x a))=v ⬝ᵥ w := by
    rw [k]
    apply sum_congr rfl
    intro b _
    unfold mixedMatrix
    rw [mixed_swap]
    ring
  have F : mixedForm V t i x (insert a s)=v ⬝ᵥ v+v ⬝ᵥ w+(v ⬝ᵥ w+mixedForm V t i x s) := by
    unfold mixedForm
    simp only [sum_insert h,sum_add_distrib]
    rw [r,j,k]
  have A : mixedVector V t i x (insert a s) (t a)=v+w := by
    unfold mixedVector
    rw [sum_insert h,sub_self,oneCoefficientFlow,zero_smul,NormedSpace.exp_zero,
      ContinuousLinearMap.one_apply]
    rfl
  have mass (z : J → ℝ) : legMass z=z ⬝ᵥ z := by simp [legMass,dotProduct,pow_two]
  rw [F,A,mass,mass,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm w v]
  unfold w
  ring

theorem mixed_lower (t : ι → ℝ) (i : ι → J → ℝ) (x : ι → ℝ) (s : Finset ι) :
    ∀ u : ℝ, (∀ a ∈ s, u≤t a) → legMass (mixedVector U t i x s u)≤mixedForm U t i x s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u hu
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      simp [mixedForm,mixedVector,legMass]
    obtain ⟨a,ha,m⟩ := s.exists_min_image t h
    have p (b) (hb : b ∈ s.erase a) := m b (mem_of_mem_erase hb)
    have j := ih (s.erase a) (erase_ssubset ha) (t a) p
    have k := mixed_insert U t i x (notMem_erase a s) p
    rw [insert_erase ha] at k
    rw [mixed_move U t i x s u (t a)]
    apply (coefficient_contraction hν zero_le_one he hs _ (sub_nonneg.mpr (hu a ha))).trans
    linarith only [j,k]

theorem mixed_remainder (t : α → ℝ) (i : α → J → ℝ) (ht : ∀ a,0≤t a) :
    (mixedMatrix U t i - of (fun a b => oneCoefficientFlow U (t a) (i a) ⬝ᵥ oneCoefficientFlow U (t b) (i b))).PosSemidef := by
  let v := fun a => oneCoefficientFlow U (t a) (i a)
  change (mixedMatrix U t i - of (fun a b => v a ⬝ᵥ v b)).PosSemidef
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(show (mixedMatrix U t i).IsHermitian by ext; simp only [conjTranspose_apply,star_trivial,mixedMatrix]; exact mixed_swap _ _ _ _ _).sub (row_gram_psd v).isHermitian,fun x => ?_⟩
  rw [star_trivial,sub_mulVec,dotProduct_sub,row_gram_form,sub_nonneg]
  simpa only [v,mixedForm,legMass,mixedVector,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,sub_zero,dotProduct,mulVec,mul_sum] using
    mixed_lower hν he hs t i x univ 0 (fun a _ => ht a)

end
end SlabHeat3D.EulerSum
