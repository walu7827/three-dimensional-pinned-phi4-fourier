import SlabHeat3D.Near196Mass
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
local notation "Mat" => Matrix I I ℝ
local notation "Rows" => Matrix I J ℝ
local notation "X" => ComplexSlots J k
open Matrix

/-- Pick one displacement even on small transverse tori. The mask
prevents double counting when several displacements give the same site. -/
def label196 (r : ℕ) (i j : I) : RelativeStep :=
  if h : slabSteps i j≤r then (cover192 h).choose else (0,0,0)

def mask196 (r : ℕ) (u : RelativeStep) (i : I) : ℂ :=
  if slabSteps i (shift192 n M u i)≤r ∧ label196 r i (shift192 n M u i)=u then 1 else 0

theorem expand196 (r : ℕ) (i : I) (f : I → ℂ) (far : ∀ j,r<slabSteps i j → f j=0) :
    (∑ j,f j)=∑ u ∈ box192 r,mask196 r u i*f (shift192 n M u i) := by
  classical
  have e (j : I) : f j=∑ u ∈ box192 r,
      if shift192 n M u i=j then mask196 r u i*f j else 0 := by
    by_cases h : slabSteps i j≤r
    · have t : label196 r i j ∈ box192 r ∧ shift192 n M (label196 r i j) i=j := by
        rw [label196,dif_pos h]
        exact (cover192 h).choose_spec
      rw [sum_eq_single_of_mem _ t.1]
      · simp [mask196,t.2,h]
      intro u _ ne
      split
      · rename_i eq
        simp [mask196,eq,Ne.symm ne]
      · rfl
    simp [far j (lt_of_not_ge h)]
  calc
    _ = ∑ j,∑ u ∈ box192 r,if shift192 n M u i=j then mask196 r u i*f j else 0 :=
      sum_congr rfl fun j _ => e j
    _ = _ := by rw [sum_comm]; simp

def component196 (b : Bool) (i : I) : J := if b then .inr i else .inl i

def legWeight196 (r : ℕ) (L : Rows) (v : RelativeStep) (b : Bool) (i : I) : ℂ :=
  mask196 r v i*L i (component196 b (shift192 n M v i))

theorem expand_row196 (B : Mat) {r : ℕ} {L : Rows} (l : near192 id site192 r L)
    (i : I) (x : J) :
    (oldRow192 B L i x:ℂ)=∑ v ∈ box192 r,∑ b,
      legWeight196 r L v b i*lagRow44 B b (shift192 n M v i) x := by
  have h (b : Bool) := expand196 r i
    (fun j => (L i (component196 b j):ℂ)*lagRow44 B b j x)
    (fun j hj => by
      have z : L i (component196 b j)=0 := l i _ (by cases b <;> exact hj)
      simp only [z,Complex.ofReal_zero,zero_mul])
  rw [old_row_expand192,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_sum,sum_comm,
    Fintype.sum_bool,add_comm]
  have u := congrArg₂ (· + ·) (h true) (h false)
  simpa only [legWeight196,component196,lagRow44,reading_row_zero,Complex.ofReal_mul,
    Bool.false_eq_true,↓reduceIte,mul_assoc] using u

def weight196 (r d : ℕ) (F G : Mat) (L : Rows) (u v : RelativeStep) (b : Bool) (j : I) : ℂ :=
  let i := shift192 n M u j
  mask196 r u j*((F i j:ℂ)*G i j)*legWeight196 d L v b i

def shifted196 (B : Mat) (r d : ℕ) (F G : Mat) (L : Rows) (H : I → X)
    (u v : RelativeStep) (b : Bool) :=
  mixedSlots (lagRow44 B false) (lagRow44 B b ∘ (shift192 n M v ∘ shift192 n M u))
    (fun j => weight196 r d F G L u v b j • H (shift192 n M u j))

theorem contact_expand196 (B : Mat) {F : Mat} (G : Mat) (H : I → X) {r d : ℕ} {L : Rows}
    (f : range192 r F) (l : near192 id site192 d L) :
    contact196 B F G (oldRow192 B L) H=
      ∑ u ∈ box192 r,∑ v ∈ box192 d,∑ b,shifted196 B r d F G L H u v b := by
  funext x
  simp only [contact196,shifted196,mixedSlots,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    attachLeg,Function.comp_apply]
  rw [sum_comm (s:=box192 r)]
  simp_rw [sum_comm (s:=univ (α:=Bool)) (t:=univ (α:=I))]
  simp_rw [sum_comm (s:=box192 r) (t:=univ (α:=I))]
  rw [sum_comm (s:=box192 d)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm (s:=box192 d)]
  refine (expand196 r j _ (fun i h => ?_)).trans ?_
  · rw [f i j (by rwa [slab_steps_symm]),Complex.ofReal_zero,zero_mul,zero_mul]
  apply sum_congr rfl
  intro u _
  rw [expand_row196 B l]
  simp only [sum_mul,mul_sum,weight196]
  exact sum_congr rfl fun v _ => sum_congr rfl fun b _ => by ring

end
end SlabHeat3D.EulerSum
