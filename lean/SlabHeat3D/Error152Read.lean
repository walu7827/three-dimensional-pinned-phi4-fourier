import SlabHeat3D.Error152Point
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

def remainder152 (A : Mat) (T ξ : ℝ) :=
  odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z 0 T ξ)

theorem remainder152_mix (T ξ : ℝ) (A D : Mat) (c d : ℂ) :
    remainder152 p a s (c • A+d • D) T ξ=
      c • remainder152 p a s A T ξ+d • remainder152 p a s D T ξ := by
  let f := fun X => collect152 fun v w y z => error152 U K Δ ε X v w y z 0 T ξ
  have e : f (c • A+d • D)=c • f A+d • f D := by
    unfold f collect152
    rw [Finset.smul_sum,Finset.smul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _ => error152_mix p a s (labels152_once j) T ξ A D c d
  change odd152 (f (c • A+d • D))=c • odd152 (f A)+d • odd152 (f D)
  rw [e]
  ext i j
  simp only [odd152,of_apply,packetOdd,packetSym,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def errorRead152 (T ξ : ℝ) (A : J → J → ℂ) :=
  sourceRead ν 1 ε T ξ (testE152 p a s (Matrix.of A) T ξ)

theorem errorRead152_mix (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ)
    (A D : J → J → ℂ) (c d : ℂ) :
    errorRead152 p a s T ξ (c • A+d • D)=
      c*errorRead152 p a s T ξ A+d*errorRead152 p a s T ξ D := by
  let E := fun X : J → J → ℂ => remainder152 p a s (Matrix.of X) T ξ
  let R := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
  have r : ReadsPolys 2 R := oscillatory_reads p a hn ht ξ
  have h (X) := wick152_poly p a s (E X)
  change R (wick152 U (remainder152 p a s (c • Matrix.of A+d • Matrix.of D) T ξ))=
    c*R (wick152 U (E A))+d*R (wick152 U (E D))
  rw [remainder152_mix,wick152_add,wick152_scale,wick152_scale,
    r.add (Submodule.smul_mem _ c (h A)) (Submodule.smul_mem _ d (h D)),r.scale (h A),r.scale (h D)]

def errorBound152 (ν B d e : ℝ) (n : ℕ) :=
  let b := 6*budget152 ν d e 0 (B*n)
  Real.sqrt B*polarSize ν (((1+1/ν)*(b+b))*(1+1/ν))

theorem errorRead152_bound (hp : 0<ε) (hn : 0<n) {B d : ℝ} (hb : 0≤B)
    {A : J → J → ℂ} (k : 0≤d) (h : PairBound A d) (ξ : ℝ) :
    ‖errorRead152 p a s (B*n) ξ A‖≤errorBound152 ν B d ε n := by
  have t : 0≤B*n := by positivity
  have q : Real.sqrt (B*n/((n:ℝ)+1))≤Real.sqrt B :=
    Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by linarith))
  have m := source_read_bound p zero_le_one a hn ξ t (temperate_complex_mem p zero_le_one a
    (phase_polys_growth (wick152_poly p a s (remainder152 p a s (Matrix.of A) (B*n) ξ))))
  exact m.trans (mul_le_mul q (r17_152_bounds p a s hp (A:=Matrix.of A) k h le_rfl t ξ).2.2
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end SlabHeat3D.EulerSum
