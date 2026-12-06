import SlabHeat3D.Return44CrossLimit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "Rows" => S → J → ℂ
local notation "Quad" => J → J → ℂ
local notation "Tensor" => ComplexSlots J 4

def exchange44 (P Q G : Rows) (i l : S) :=
  returnMomentum P i l*rowJoin Q G i l+rowJoin P G i l*returnMomentum Q i l

def exchangeBlock44 (G P Q Y Z : Rows) : Tensor :=
  fun b => block44 (exchange44 P Q G) Y Z (b 0,b 1) (b 2,b 3)

/-- The ordered labels give six choices of two a rows, and three
choices in each order for a,b. Pair the derivative with the exchanged
single contraction before estimating either same-site pair. -/
theorem exchange44_labels (P Q G : Rows) :
    physical44 ![P,P,P,Q] G=
      (9:ℂ) • (exchangeBlock44 G P P P Q+exchangeBlock44 G P Q P P) := by
  funext b
  let f := fun (V W Y Z : Rows) => block44
    (fun i l => returnMomentum V i l*rowJoin W G i l) Y Z (b 0,b 1) (b 2,b 3)
  have e (V W Y Z : Rows) : exchangeBlock44 G V W Y Z b=f V W Y Z+f W V Y Z := by
    unfold exchangeBlock44 f
    simp only [block44_entry,exchange44,add_mul,sum_add_distrib]
    simp only [mul_comm (rowJoin V G _ _) (returnMomentum W _ _)]
  simp only [physical44,Pi.smul_apply,smul_eq_mul,Pi.add_apply,e,
    Fin.sum_univ_four,Fin.sum_univ_three]
  change (3:ℂ)*((f P P P Q+f P P P Q+f P Q P P)+
    (f P P P Q+f P P P Q+f P Q P P)+(f P P P Q+f P P P Q+f P Q P P)+
    (f Q P P P+f Q P P P+f Q P P P))=_
  ring

theorem exchange44_native (A : Quad) (t : ℝ) :
    let P := native44 U A t 0
    let Q := native44 U A t 3
    slots44 U A t 1=(9:ℂ) •
      (exchangeBlock44 (cov44 U) P P P Q+exchangeBlock44 (cov44 U) P Q P P) := by
  intro P Q
  rw [physical44_exact hν he hs,show native44 U A t=![P,P,P,Q] by
    funext j; fin_cases j <;> rfl]
  exact exchange44_labels P Q _

/-- False contracts e,e. True contracts y,z. -/
def sameTrace44 (D : Quad) (r : Bool) (T : Tensor) (x y : J) :=
  ∑ a,∑ b,D a b*T (if r then ![x,y,a,b] else ![a,b,x,y])

theorem same44_native (D A : Quad) (r : Bool) (t : ℝ) (x y : J) :
    let P := native44 U A t 0
    let Q := native44 U A t 3
    sameTrace44 D r (slots44 U A t 1) x y=9*(
      sameTrace44 D r (exchangeBlock44 (cov44 U) P P P Q) x y+
      sameTrace44 D r (exchangeBlock44 (cov44 U) P Q P P) x y) := by
  dsimp only
  rw [exchange44_native hν he hs]
  simp only [sameTrace44,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,sum_add_distrib,
    mul_sum,mul_left_comm (D _ _) (9:ℂ)]

end
end SlabHeat3D.EulerSum
