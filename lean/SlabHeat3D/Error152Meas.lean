import SlabHeat3D.Error152Chart
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

theorem error152_meas {A : ℝ → J → J → ℂ} (m : ∀ i j,Measurable (fun η => A η i j))
    (T : ℝ) (v w y z : Fin 4) (b e : J) :
    Measurable (fun η => error152 U K Δ ε (Matrix.of (A η)) v w y z 0 T (η/n) b e) := by
  have r := native44_measurable U m
  have g : Measurable (fun x : ℝ × ℝ => point152 U (Matrix.of (A x.1)) y z
      (ordered152 U Δ (Matrix.of (A x.1)) v w) (x.1/n) x.2 b e) := by
    have f (i l k) : Measurable (fun x : ℝ × ℝ =>
        error150 Δ (native44 U (A x.1) x.2 l) (native44 U (A x.1) x.2 k) i) := by
      simp only [error150,cPair,returnMomentum,q149]
      exact Finset.measurable_fun_sum _ fun j _ => Finset.measurable_fun_sum _ fun u _ =>
        ((r l i (.inr j)).mul measurable_const).mul (r k i (.inl u))
    have ph : Measurable (fun x : ℝ × ℝ => portPhase (x.1/n) x.2) := by unfold portPhase; fun_prop
    simp only [point152,of_apply,ordered152]
    exact ph.mul (Finset.measurable_fun_sum _ fun i _ =>
      ((f i v w).add (f i w v)).mul ((r y i b).mul (r z i e)))
  have j (t : ℝ) : Measurable (fun η => point152 U (Matrix.of (A η)) y z
      (coeff152 U K Δ ε (Matrix.of (A η)) v w) (η/n) t b e) := by
    have aux := (coeffPoint152_meas p a s m v w y z b e).comp
      (show Measurable (fun η : ℝ => (η,t)) from measurable_id.prodMk measurable_const)
    exact aux
  exact ((j 0).sub (j T)).add
    (g.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc 0 T))).measurable

theorem errorRead152_meas (hn : 0<n) {T : ℝ} (ht : 0≤T)
    {A : ℝ → J → J → ℂ} (m : ∀ i j,Measurable (fun η => A η i j)) :
    Measurable (fun η => errorRead152 p a s T (η/n) (A η)) := by
  let X := fun η => collect152 fun v w y z => error152 U K Δ ε (Matrix.of (A η)) v w y z 0 T (η/n)
  have q (i j) : Measurable (fun η => X η i j) := by
    simp only [X,collect152,Matrix.sum_apply]
    exact Finset.measurable_fun_sum _ fun _ _ => error152_meas p a s m T _ _ _ _ i j
  have e (η) : errorRead152 p a s T (η/n) (A η)=
      ∑ b,halfSlots (hessian152 U (odd152 (X η))) b*
        sourceRead ν 1 ε T (η/n) (fun x => (energyAppell U (referenceGibbs U) b x:ℂ)) :=
    wick_read_sum p a s (show 2≤2 by decide) (oscillatory_reads p a hn ht _) _
  simp_rw [e]
  refine Finset.measurable_fun_sum _ fun b _ => Measurable.mul ?_
    (fixed42_measurable p a T (phase_polys_growth (wick_label_poly p a s b)).1.continuous)
  unfold halfSlots
  exact measurable_const.mul (chartRead152_meas p a s q _ _)

end
end SlabHeat3D.EulerSum
