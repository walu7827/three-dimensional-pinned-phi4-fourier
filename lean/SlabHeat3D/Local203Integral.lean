import SlabHeat3D.Local203Point
import SlabHeat3D.Local203Tail
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "Vol" => slabVolume n M

private theorem integral_size203 {μ : Measure ℝ} {y : ℝ → X} {b : ℝ → ℝ}
    (i : Integrable y μ) (j : Integrable b μ) (h : ∀ᵐ t ∂μ,layerSize (y t)≤b t) :
    layerSize (∫ t,y t ∂μ)≤∫ t,b t ∂μ := by
  have u := integrable_pi_iff.mp i
  have pos : 0<Real.sqrt Vol := Real.sqrt_pos.mpr slab_volume_pos
  rw [layerSize,div_le_iff₀ pos,←integral_mul_const,
    show (∫ t,y t ∂μ)=fun v => ∫ t,y t v ∂μ from funext (eval_integral u)]
  exact length_integral_le u (j.mul_const _) (h.mono fun _ v => (div_le_iff₀ pos).mp v)

def next203 (A : Mat) (R ξ : ℝ) (x : X) :=
  ∫ t in Icc (0:ℝ) R,trianglePhase R ξ t • action197 A t true x

private theorem extend203 (A : Mat) {R T : ℝ} (h : R≤T) (ξ : ℝ) (x : X) :
    let y := fun t => clock203 R ξ t • action197 A t true x
    IntegrableOn y (Ioc (0:ℝ) T) ∧ next203 A R ξ x=∫ t in Ioc (0:ℝ) T,y t := by
  let g := fun t => trianglePhase R ξ t • action197 A t true x
  have e : (fun t => clock203 R ξ t • action197 A t true x)=(Iic R).indicator g := by
    funext t
    by_cases ht : t ∈ Iic R <;> simp [clock203,indicator_of_mem,indicator_of_notMem,ht,g]
  have c : Continuous g := (triangle_cont203 R ξ).smul (action_cont203 A x)
  dsimp only
  rw [e,setIntegral_indicator measurableSet_Iic,show Ioc (0:ℝ) T ∩ Iic R=Ioc 0 R by
    ext t; simp only [mem_inter_iff,Set.mem_Ioc,Set.mem_Iic]; exact
      ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,z.2.trans h⟩,z.2⟩⟩]
  exact ⟨c.integrableOn_Ioc.indicator measurableSet_Iic,integral_Icc_eq_integral_Ioc⟩

/-- Remove the next layer's weight and integrate the product K(t)U(t)*.
The majorant uses no long-time estimate for the open board. -/
theorem integral203 {R T η b : ℝ} (hr : 0<R) (h : R≤T) (x : X)
    (hx : tensorEstimate201 U η x b)
    {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0)) (q : ∀ t,0<t → 0≤f t)
    (d : ∀ t ∈ Icc (0:ℝ) T,‖kernel197 U t true‖≤f t) :
    layerSize (next203 U R (η/n) x-slots203 x (∫ t in Icc (0:ℝ) T,returnMatrix203 U t))≤
      ((k+1:ℕ):ℝ)*b*tail203 f n R η := by
  let L := (slots203 x).toContinuousLinearMap
  have c : Continuous (fun t => L (returnMatrix203 U t)) := L.continuous.comp (return_cont203 U)
  obtain ⟨iy,eq⟩ := extend203 U h (η/n) x
  have j := (majorant203 i q n R η).1
  have bp := (layer_size_nonneg x).trans hx.1
  have kp : 0≤((k+1:ℕ):ℝ)*b := by positivity
  change layerSize (next203 U R (η/n) x-L _)≤_
  rw [eq,integral_Icc_eq_integral_Ioc,←L.integral_comp_comm (return_cont203 U).integrableOn_Ioc,
    ←integral_sub iy c.integrableOn_Ioc]
  have u : (∫ t in Ioc (0:ℝ) T,f t*cost203 n R η t)≤tail203 f n R η := by
    refine setIntegral_mono_set j ?_ (Eventually.of_forall fun _ ht => ht.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (q t ht) (cost_bound203 _ _ (le_of_lt ht)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u kp)
  rw [←integral_const_mul]
  refine integral_size203 (iy.sub c.integrableOn_Ioc)
    ((j.mono_set Ioc_subset_Ioi_self).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (point203 p a s hr ht.1.le x hx).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (d t ⟨ht.1.le,ht.2⟩) (cost_bound203 _ _ ht.1.le).1) kp)

end
end SlabHeat3D.EulerSum
