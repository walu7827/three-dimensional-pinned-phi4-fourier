import SlabHeat3D.Parts152Drift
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

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
local notation "C" => primitive150 U K Δ ε
open Matrix

def coeff152 (W L X : Root) (e : ℝ) (A : Mat) (v w : Fin 4) (t : ℝ) (i : S) :=
  primitive150 W L X e A v w i t

def ordered152 (W X : Root) (A : Mat) (v w : Fin 4) (t : ℝ) (i : S) :=
  error150 X (native44 W A t v) (native44 W A t w) i+
  error150 X (native44 W A t w) (native44 W A t v) i

theorem coeff152_cont (A : Mat) (v w : Fin 4) (i : S) :
    Continuous (fun t => coeff152 U K Δ ε A v w t i) :=
  continuous_iff_continuousAt.mpr fun t => (r17_150 p a s A v w i t).continuousAt

theorem ordered152_cont (W X : Root) (A : Mat) (v w : Fin 4) (i : S) :
    Continuous (fun t => ordered152 W X A v w t i) := by
  simp only [ordered152,error150,cPair,returnMomentum,q149]
  have h := native44_cont W A
  fun_prop

theorem point152_deriv (A : Mat) (v w y z : Fin 4) (ξ t : ℝ) (b c : J) :
    let F := point152 U A y z (coeff152 U K Δ ε A v w) ξ
    let R := point152 U A y z (fun r i => -deriv (C A v w i) r) ξ
    HasDerivAt (fun r => F r b c)
      (((ξ:ℂ)*Complex.I)*F t b c+generator152 U (F t) b c-R t b c) t := by
  intro F R
  have h := (port_phase_deriv ξ t).fun_mul (HasDerivAt.fun_sum (u:=univ) fun i _ =>
    ((r17_150 p a s A v w i t).differentiableAt.hasDerivAt).fun_mul
      ((native44_deriv p a s A y i b t).fun_mul (native44_deriv p a s A z i c t)))
  apply h.congr_deriv
  unfold F R
  rw [generator152_read]
  simp only [point152,of_apply,coeff152,sum_add_distrib,neg_mul,sum_neg_distrib]
  ring

theorem generator152_cont (W : Root) (F : ℝ → Mat)
    (h : ∀ b c,Continuous (fun t => F t b c)) (b c : J) :
    Continuous (fun t => generator152 W (F t) b c) := by
  simp only [generator152,Matrix.add_apply,Matrix.mul_apply,transpose_apply]
  fun_prop

end
end SlabHeat3D.EulerSum
