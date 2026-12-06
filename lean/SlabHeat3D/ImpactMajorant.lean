import SlabHeat3D.PhysicalImpactTerm
import SlabHeat3D.StoppedError
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)

open PacketTopology
variable {ν ℓ X T : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (p : ∀ n,Face (m n)) {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (s : Bool) {k : ℝ} (hk : Real.sin k≠0)
    {b : ℕ → ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1) (hb : Tendsto (fun n => b n/n) atTop (𝓝 X))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
local notation "D" => limitingNormalMass ν y z
local notation "P" => (fun n => slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n) g)
local notation "τ" => impactTime D X s k
local notation "x" => (fun n => flightInput (P n) (p n))
variable (hT : 0≤T) (J : ℕ)
    (gap : rayGap (limitingNormalMass ν y z) X T s k J ∈ Set.Ioo (0:ℝ) 1)
    {ρ : ℝ} (hw : ImpactWindows (limitingNormalMass ν y z) X T s k J ρ)
local notation "R" => wallReflectivity D k
variable (hg1 : (∫ u,‖g u‖^2)=1)
include scale hy hz hg hk hx hb hg1
include hT gap hw

/-- R6 before (50), after reassembling the whole signed read. The
three surviving costs are the phase, stopped vector and scalar tail. -/
theorem physical_impact_majorant (l q : ℝ) :
    ∃ err : ℕ → ℝ,Tendsto err atTop
      (𝓝 ((J:ℝ)*(|l/q| *(|ℓ| *ρ))+(1/2)*Real.sqrt (R^J)+
        ‖(∑ i ∈ Finset.range J,impactTerm D X ℓ k l q s i)-impactSymbol D X ℓ k l q s‖)) ∧
      ∀ᶠ n in atTop,cLength ((fun i => ∑ j,faceHessian (U n) (l*ε n^2/q) i j*x n j)-
        impactSymbol D X ℓ k l q s • x n)≤err n := by
  let ξ := fun n => l*ε n^2/q
  let f := impactTerm D X ℓ k l q s
  let Z := impactSymbol D X ℓ k l q s
  let C := ‖(∑ i ∈ Finset.range J,f i)-Z‖
  let a := fun n => cLength (signedRead (U n) (x n) (ξ n) (outsideImpacts n T ρ τ J))
  let w := fun n => slabEvolution (U n) (T*n) (x n)
  have out : Tendsto a atTop (𝓝 0) :=
    (physical_impact_reads hν he hs scale p hy hz g hg s hk hx hb hT J gap hw ξ).1
  choose! e lim bound using (physical_impact_term hν he hs scale p hy hz g hg s hk hx hb hT J gap hw hg1 l q)
  have hits : Tendsto (fun n => ∑ i ∈ Finset.range J,e i n) atTop
      (𝓝 ((J:ℝ)*(|l/q| *(|ℓ| *ρ)))) := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      tendsto_finset_sum (Finset.range J) (fun i hi => lim i (Finset.mem_range.mp hi))
  have surv : Tendsto (fun n => cLength (w n)) atTop (𝓝 (Real.sqrt (R^J))) :=
    (physical_forward_mass (t:=fun n => T*n) hν he hs scale p hy hz g hg s hk hx hb
      (fixed_ray_time T) (Eventually.of_forall fun n => mul_nonneg hT (Nat.cast_nonneg n))
      J gap hg1).sqrt
  have v : Tendsto (fun n => cLength (x n)) atTop (𝓝 1) := by
    simp_rw [flight_input_length]
    exact open_packet_length g hg1 hx (packet_center_ratio hb)
  refine ⟨fun n => a n+(∑ i ∈ Finset.range J,e i n)+(1/2)*cLength (w n)+C*cLength (x n),?_,?_⟩
  · simpa only [zero_add,mul_one] using ((out.add hits).add (surv.const_mul (1/2))).add (v.const_mul C)
  have all := (eventually_all_finset (I:=Finset.range J)).mpr
    (fun i hi => bound i (Finset.mem_range.mp hi))
  filter_upwards [all,eventually_gt_atTop 0] with n h hn
  exact (stopped_error_bound hν (he n) (hs n) hw hT hn (x n) (ξ n) f Z).trans
    (add_le_add (add_le_add (add_le_add le_rfl (sum_le_sum h)) le_rfl) le_rfl)

end
end SlabHeat3D
