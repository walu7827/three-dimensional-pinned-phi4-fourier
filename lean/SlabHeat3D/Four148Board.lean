import SlabHeat3D.Four148Attach
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ
local notation "Ph" => Phase n M
local notation "O" => Offset n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε

local notation "Tags" => Fin 3 → Bool
local notation "Moves" => Fin 3 → O

def boardFour148 (V : Root) (μ : Measure Ph) (A : Mat) (t : ℝ) (b : Kept148)
    (v : Fin 4) (u : Tags) (d : Moves) : Mat :=
  let T := fun j : Fin 3 => tailEdge148 V A t v (takeFour148 b j.succ) (u j) (d j)
  fixedFour148 (place148 (retain148 b 1)) (blockWeight (anchored148 μ u) d)
    (fun l i => link148 V A t v i l) (T 0) (T 1) (T 2)
    (legs148 V A t v (retain148 b 0)) (legs148 V A t v (retain148 b 1))

theorem boardFour148_eq (V : Root) (μ : Measure Ph) (A : Mat) (t : ℝ) (b : Kept148)
    (h : count148 (rest148 b)=2 ∨ count148 (rest148 b)=3)
    (v : Fin 4) (u : Tags) (d : Moves) (c e : J) :
    boardFour148 V μ A t b v u d c e=
      ∑ f : Bool → S,link148 V A t v (f false) (f true)*
        outside148 (legs148 V A t v) f b ![c,e]*
        (blockWeight (anchored148 μ u) d (f true)*
          ∏ j : Fin 3,shifted148
            (nativeFour148 V (contracted148 (legs148 V A t v) f b) j.succ)
            (u j) (d j) (f true)) := by
  obtain ⟨x,y,z,w⟩ := shapeFour148 b h
  rw [←(sites148 S).symm.sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  change _=link148 V A t v i l*outside148 (legs148 V A t v) ((sites148 S).symm (i,l)) b ![c,e]*
    (blockWeight (anchored148 μ u) d l*_)
  simp only [outside148,Fin.prod_univ_two,Fin.prod_univ_three,nativeFour148,contracted148,
    show (0 : Fin 3).succ=(1 : Fin 4) from rfl,show (1 : Fin 3).succ=(2 : Fin 4) from rfl,
    show (2 : Fin 3).succ=(3 : Fin 4) from rfl,x,y,z]
  rcases w with ⟨m,n⟩|⟨m,n⟩ <;>
    simp only [m,n,Bool.false_eq_true,if_false,if_true,tailEdge148,mul_assoc] <;> rfl

theorem boardFour148_sum (A : Mat) (t : ℝ) {r : ℕ} (h : r=2 ∨ r=3) :
    (Matrix.of fun c e => collect148 (labelledSixth U A t) (connected148 U G r) 2 ![c,e])=
      ∑ b ∈ incidence148 r,∑ v,∑ u,∑ d,boardFour148 U G A t b v u d := by
  ext c e
  simp only [Matrix.of_apply,four148_point p a s,offsetPoint148,Matrix.sum_apply]
  refine sum_congr rfl fun b hb => sum_congr rfl fun v _ => ?_
  have z : count148 (rest148 b)=2 ∨ count148 (rest148 b)=3 := (mem_filter.mp hb).2.symm ▸ h
  simp only [boardFour148_eq _ _ _ _ b z,displacement148,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end
end SlabHeat3D.EulerSum
