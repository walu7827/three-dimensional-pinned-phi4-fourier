import SlabHeat3D.TimeDensityIdentity
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

/-- The board and frequency input in (181), independent of the time
test. The two concrete input families still have to supply these data. -/
structure DensityInput (ν B A H L G : ℝ) (n : ℕ) where
  M : ℕ
  [inst : NeZero M]
  aspect : (n:ℝ)≤A*M
  ε : ℝ
  he : 0≤ε
  scale : ε*Real.sqrt n≤H
  hs : 3*ε<ν^4
  b : ℝ → ℂ
  ib : Integrable b
  mass : (∫ η,‖b η‖)≤L
  kernel : ∀ t,B≤t → (∫ η : ℝ,portPhase η t*b η)=0
  s : Set ℝ
  v : ℝ → ComplexSlots (SlabCoord (Site n M)) 2
  ms : MeasurableSet s
  nonneg : ∀ t ∈ s,0≤t
  hv : ∀ i,IntegrableOn (fun t => v t i) s
  op : ∀ η (x : SlabCoord (Site n M) → ℂ),
    cMass (fun y => ∑ i,x i*frequencyInput n M s v η ![i,y])≤G^2*cMass x

variable {ν B A H L G : ℝ} {n : ℕ}
local notation "T" => B*(n:ℝ)
local notation "μ₀" => volume.restrict (Icc (0:ℝ) T)

namespace DensityInput
variable (x : DensityInput ν B A H L G n)

def test (w : ℝ → ℂ) (hw : MemLp w 2 μ₀)
    (unit : ∀ᵐ t ∂μ₀,‖w t‖≤1) : SignedInput ν B A H L G n :=
  @SignedInput.mk ν B A H L G n x.M x.inst x.aspect x.ε x.he x.scale x.hs w hw unit
    x.b x.ib x.mass x.kernel x.s x.v x.ms x.nonneg x.hv x.op

def density (hν : 0<ν) :=
  letI := x.inst
  signedTimeDensity hν (by norm_num : (0:ℝ)≤1) x.he x.hs x.b
    (frequencyInput n x.M x.s x.v) T

theorem density_cont (hν : 0<ν) (hb : 0<B) (hn : 0<n) : Continuous (x.density hν) := by
  letI := x.inst
  exact signed_time_continuous hν (by norm_num : (0:ℝ)≤1) x.he hn x.hs x.b _
    (by positivity : 0≤T) (late_frequency_input hn x.ib x.kernel x.ms x.nonneg x.hv)

theorem density_eq (hν : 0<ν) (hb : 0<B) (hn : 0<n) {w : ℝ → ℂ} (hw : MemLp w 2 μ₀) :
    letI := x.inst
    (∫ t,w t*x.density hν t ∂μ₀)=
      ∫ η,densityFrequency hν (by norm_num : (0:ℝ)≤1) x.he x.hs T w x.b
        (frequencyInput n x.M x.s x.v) η := by
  letI := x.inst
  exact (time_density_identity hν (by norm_num : (0:ℝ)≤1) x.he hn x.hs x.b _
    (by positivity : 0≤T) (late_frequency_input hn x.ib x.kernel x.ms x.nonneg x.hv) hw).2.2.symm

end DensityInput

/-- (182) now tested on the signed time density. -/
theorem time_density_bound (hν : 0<ν) (hb : 0<B) (ha : 0≤A) (hp : 1≤H)
    (lp : 0≤L) (gp : 0≤G) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ x : DensityInput ν B A H L G n,
      ∀ w : ℝ → ℂ,MemLp w 2 (volume.restrict (Icc (0:ℝ) (B*n))) →
      ‖∫ t in Icc (0:ℝ) (B*n),w t*x.density hν t‖≤
        C*(timeSize (B*n) w/Real.sqrt n+markIntegral (B*n) w) := by
  obtain ⟨c,cp,h⟩ := macro_weight_estimate hν hb ha hp
  refine ⟨c*L*G,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n p hn
  intro x w hw
  letI := x.inst
  obtain ⟨_,q⟩ := p x.M x.aspect x.ε x.he x.scale
  have e := (q w x.b hw x.ib x.kernel x.s x.v G x.ms x.nonneg x.hv gp x.op).2
  rw [x.density_eq hν hb hn hw]
  apply e.trans
  have d : 0≤timeSize (B*n) w := Real.sqrt_nonneg _
  have a := mark_integral_nonneg (B*n) w
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left x.mass cp.le) gp) (by positivity)

end
end SlabHeat3D
