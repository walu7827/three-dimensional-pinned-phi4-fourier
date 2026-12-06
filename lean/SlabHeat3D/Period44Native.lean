import SlabHeat3D.Period44Exchange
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
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

local notation "Quad" => J → J → ℂ
local notation "Vol" => slabVolume n M

def scalarPosition44 (d : ℝ) : Quad
  | .inl i,.inl j => if i=j then (d:ℂ) else 0
  | _,_ => 0

def positionTrace44 (W : Root) (D A : Quad) (t : ℝ) :=
  sameTrace44 D false (slots44 W A t 1)

def traceError44 (W : Root) (ν ε d : ℝ) (A : Quad) (t : ℝ) :=
  rowGap Vol (positionTrace44 W (fun x y => delta44 W ν ε x y/(ε:ℂ)^2) A t)
    (positionTrace44 W (scalarPosition44 d) A t)

/-- Return to the original ordered fourth tensor, with both exchanges
and the factor nine. Only the inner diagonal has been replaced. -/
theorem period44_native (d : ℝ) {A : Quad} {b t : ℝ} (p : 0≤b)
    (a : PairBound A b) (ht : 0≤t) :
    traceError44 U ν ε d A t≤
      36*(longRows44 ν b)^5*diagonalError44 (scaledPosition44 U ν ε) d := by
  let D := fun x y => delta44 U ν ε x y/(ε:ℂ)^2
  let E := scalarPosition44 (n:=n) (M:=M) d
  obtain ⟨f,g⟩ := long44_rows hν he hs p a t ht
  have q := long_rows44_nonneg ν b
  have w := row_gap_scale (row_gap_add
    (period44_pair q (f 0) (f 0) g (f 0) (f 3) D E)
    (period44_pair q (f 0) (f 3) g (f 0) (f 0) D E)) (9:ℂ)
  have e (F : Quad) : positionTrace44 U F A t=
      fun x y => 9*(sameTrace44 F false
        (exchangeBlock44 (cov44 U) (native44 U A t 0) (native44 U A t 0)
          (native44 U A t 0) (native44 U A t 3)) x y+
        sameTrace44 F false
        (exchangeBlock44 (cov44 U) (native44 U A t 0) (native44 U A t 3)
          (native44 U A t 0) (native44 U A t 0)) x y) :=
    funext fun x => funext fun y => same44_native hν he hs F A false t x y
  rw [traceError44,e,e]
  refine w.trans_eq ?_
  simp only [D,E,scalarPosition44,if_true,diagonalError44,scaledPosition44,Matrix.of_apply]
  norm_num
  ring

end
end SlabHeat3D.EulerSum
