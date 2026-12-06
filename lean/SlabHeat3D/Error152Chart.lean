import SlabHeat3D.Error152Read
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

theorem coeffPoint152_meas {A : ℝ → J → J → ℂ} (m : ∀ i j,Measurable (fun η => A η i j))
    (v w y z : Fin 4) (b e : J) :
    Measurable (fun x : ℝ × ℝ => point152 U (Matrix.of (A x.1)) y z
      (coeff152 U K Δ ε (Matrix.of (A x.1)) v w) (x.1/n) x.2 b e) := by
  have r := native44_measurable U m
  have h (l i q) : Measurable (fun x : ℝ × ℝ =>
      rowJoin (native44 U (A x.1) x.2 l) (cov44 U) i q) := by
    unfold rowJoin
    exact Finset.measurable_fun_sum _ fun u _ => (r l i u).mul measurable_const
  have c (i) : Measurable (fun x : ℝ × ℝ =>
      coeff152 U K Δ ε (Matrix.of (A x.1)) v w x.2 i) := by
    simp only [coeff152,primitive150,cPair]
    exact Finset.measurable_fun_sum _ fun q _ => Finset.measurable_fun_sum _ fun l _ =>
      ((h v i q).mul measurable_const).mul (h w i l)
  have ph : Measurable (fun x : ℝ × ℝ => portPhase (x.1/n) x.2) := by unfold portPhase; fun_prop
  simp only [point152,of_apply]
  exact ph.mul (Finset.measurable_fun_sum _ fun i _ => (c i).mul ((r y i b).mul (r z i e)))

theorem chartRead152_meas {X : ℝ → Mat} (h : ∀ i j,Measurable (fun η => X η i j)) (i j : J) :
    Measurable (fun η => hessian152 U (odd152 (X η)) i j) := by
  have o (b e) : Measurable (fun η => odd152 (X η) b e) := by
    simp only [odd152,of_apply,packetOdd,packetSym]
    fun_prop
  simp only [hessian152,Matrix.mul_apply,Matrix.add_apply,transpose_apply]
  exact Finset.measurable_fun_sum _ fun b _ => (Finset.measurable_fun_sum _ fun e _ =>
    measurable_const.mul ((o e b).add (o b e))).mul measurable_const

end
end SlabHeat3D.EulerSum
