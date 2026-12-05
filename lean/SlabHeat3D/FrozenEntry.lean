import SlabHeat3D.RowExpansion
import SlabHeat3D.LocalCoefficient
import SlabHeat3D.SeparateSteps
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "N" => Fin (n+1)
local notation "V" => slabVolume n M

def followStep (A : ∀ n,S n → S n → ℂ) (h : RelativeStep) (n : ℕ) (q : FrameSpace) :=
  let a := frameAddress n (m n) q
  A n a (a+wrapStep n (m n) h)

theorem row_at_step (hm : Tendsto m atTop atTop) (t : RowTerm) (h : RelativeStep)
    (q : FrameSpace) (hx : q.2.1 ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun n => followStep (m:=m) (fun _ => rowEntry t) h n q) atTop
      (𝓝 (if t.step=h then rowValue t q.2.1 else 0)) := by
  have c : Tendsto (fun n => rowPosition (frameAddress n (m n) q).1) atTop (𝓝 q.2.1) := by
    simpa only [rowPosition,frameAddress,Nat.cast_add,Nat.cast_one] using
      cell_left_limit (tendsto_add_atTop_nat 1) hx
  have v := t.tends.mul (((fourier t.freq).continuous.comp unit_angle_cont).tendsto _ |>.comp c)
  by_cases e : t.step=h
  · subst h
    simpa only [followStep,rowEntry,if_true,rowValue,Function.comp_def] using v
  · rw [if_neg e]
    apply tendsto_const_nhds.congr'
    filter_upwards [wrap_separates hm h t.step] with n hn
    simp only [followStep,rowEntry,add_right_inj,hn,if_neg (Ne.symm e)]

theorem frozen_entry {A : ∀ n,S n → S n → ℂ} {f : PacketPoint → ℂ}
    (hm : Tendsto m atTop atTop) (a : HasRows A f) (h : RelativeStep)
    (q : FrameSpace) (hx : q.2.1 ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun n => followStep A h n q) atTop (𝓝 (localCoefficient f q.2.1 h)) := by
  unfold HasRows at a
  rcases a with ⟨ι,fi,T,b,c⟩
  letI := fi
  rw [funext c,local_finite_sum]
  simp only [followStep,b]
  exact tendsto_finset_sum _ fun i _ => row_at_step hm (T i) h q hx

theorem row_control {A : ∀ n,S n → S n → ℂ} {f : PacketPoint → ℂ}
    (a : HasRows A f) :
    ∃ (H : Finset RelativeStep) (K : ℝ), (∀ n x y,‖A n x y‖≤K) ∧
      (∀ n x y,A n x y≠0 → ∃ h ∈ H,y=x+wrapStep n (m n) h) ∧
      (∀ X h,h ∉ H → localCoefficient f X h=0) ∧
      ∀ h,Continuous (fun X => localCoefficient f X h) := by
  unfold HasRows at a
  rcases a with ⟨ι,fi,T,b,c⟩
  letI := fi
  choose k p using fun i => (T i).tends.norm.bddAbove_range
  refine ⟨Finset.univ.image (fun i => (T i).step),∑ i,k i,?_,?_,?_,?_⟩
  · intro n x y
    rw [b]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    have e : ‖(T i).weight n‖≤k i := p i ⟨n,rfl⟩
    unfold rowEntry
    split
    · rw [norm_mul,show ‖fourier (T i).freq (unitAngle (rowPosition x.1))‖=1 from Circle.norm_coe _,
        mul_one]
      exact e
    · rw [norm_zero]
      exact (norm_nonneg _).trans e
  · intro n x y e
    rw [b] at e
    obtain ⟨i,hi,t⟩ := exists_ne_zero_of_sum_ne_zero e
    refine ⟨_,mem_image_of_mem _ hi,?_⟩
    exact of_not_not fun w => t (if_neg w)
  · intro X h e
    rw [funext c,local_finite_sum]
    exact sum_eq_zero fun i hi => if_neg (fun w => e (mem_image.mpr ⟨i,hi,w⟩))
  · intro h
    simp_rw [funext c,local_finite_sum]
    apply continuous_finset_sum
    intro i _
    unfold rowValue
    split <;> fun_prop

end
end SlabHeat3D
