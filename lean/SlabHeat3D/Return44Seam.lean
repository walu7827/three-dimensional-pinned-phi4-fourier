import SlabHeat3D.Return44Inputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Vol" => slabVolume n M

def inside44 (r N x : ℕ) := r≤x ∧ x+r<N
instance inside44Dec (r N x : ℕ) : Decidable (inside44 r N x) := by unfold inside44; infer_instance

def interior44 (r : ℕ) (i : S) :=
  inside44 r (n+1) i.1.val ∧ inside44 r M i.2.1.val ∧ inside44 r M i.2.2.val
instance interior44Dec (r : ℕ) (i : S) : Decidable (interior44 r i) := by unfold interior44; infer_instance

def radius44 (d : RelativeStep) := max d.1.natAbs (max d.2.1.natAbs d.2.2.natAbs)
def lift44 (i : S) : RelativeStep := (i.1.val,i.2.1.val,i.2.2.val)

/-- At a retained base all three offsets are actual integer differences. -/
theorem interior44_shift {r : ℕ} {d : RelativeStep} {i : S}
    (h : interior44 r i) (a : radius44 d≤r) :
    lift44 (i+wrapStep n M d)=lift44 i+d := by
  simp only [radius44,max_le_iff] at a
  simp only [interior44,inside44] at h
  have f : ((i.1+(d.1:Fin (n+1))).val:ℤ)=(i.1.val:ℤ)+d.1 := by
    rw [←show (((i.1.val:ℤ)+d.1:ℤ):Fin (n+1))=i.1+d.1 by push_cast; simp,
      Fin.val_intCast,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_of_nonneg (by omega)]
  have g (x : ZMod M) (y : ℤ) (l : r≤x.val) (u : x.val+r<M) (b : y.natAbs≤r) :
      ((x+(y:ZMod M)).val:ℤ)=(x.val:ℤ)+y := by
    rw [←show (((x.val:ℤ)+y:ℤ):ZMod M)=x+y by push_cast; simp,
      ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]
  exact Prod.ext f (Prod.ext (g _ _ h.2.1.1 h.2.1.2 a.2.1) (g _ _ h.2.2.1 h.2.2.2 a.2.2))

def strip44 (r N x : ℕ) : ℝ := if inside44 r N x then 0 else 1

theorem strip44_sum {X : Type} [Fintype X] (v : X → ℕ) (inj : Function.Injective v)
    (N r : ℕ) (lt : ∀ x,v x<N) :
    (∑ i,strip44 r N (v i))≤2*r := by
  have low (f : X → ℕ) (hf : Function.Injective f) :
      (∑ i,if f i<r then (1:ℝ) else 0)≤r := by
    rw [sum_boole]
    apply Nat.cast_le.mpr
    exact (card_le_card_of_injOn (t:=range r) f
      (fun _ h => mem_range.mpr (mem_filter.mp h).2) hf.injOn).trans_eq (card_range _)
  have rev : Function.Injective (fun i => N-1-v i) := by
    intro i j e
    have := lt i
    have := lt j
    apply inj
    dsimp at e
    omega
  rw [two_mul]
  refine le_trans ?_ (add_le_add (low v inj) (low _ rev))
  rw [←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := lt i
  unfold strip44 inside44
  split_ifs <;> first | norm_num; done | omega

def fraction44 (r n M : ℕ) : ℝ := 2*r*(1/((n:ℝ)+1)+2/(M:ℝ))

theorem seam44_count (r : ℕ) :
    (∑ i : S,if interior44 r i then (0:ℝ) else 1)≤Vol*fraction44 r n M := by
  have a := strip44_sum (fun i : Fin (n+1) => i.val) Fin.val_injective (n+1) r Fin.isLt
  have b := strip44_sum ZMod.val (ZMod.val_injective M) M r ZMod.val_lt
  have h (i : S) : (if interior44 r i then (0:ℝ) else 1)≤
      strip44 r (n+1) i.1.val+strip44 r M i.2.1.val+strip44 r M i.2.2.val := by
    unfold interior44 strip44
    split_ifs <;> first | norm_num; done | tauto
  refine (sum_le_sum fun i _ => h i).trans ?_
  simp only [Fintype.sum_prod_type,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin,card_face,ZMod.card,←mul_sum]
  push_cast
  have c : (0:ℝ)<M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  unfold slabVolume area fraction44
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left a (sq_nonneg (M:ℝ)),
    mul_le_mul_of_nonneg_left b (show 0≤((n:ℝ)+1)*M by positivity)]

end
end SlabHeat3D.EulerSum
