import SlabHeat3D.Read193Layout
import SlabHeat3D.Read193Fresh
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem new_length193 (σ : Sh) {t h D C : ℝ} (ht : 0≤t) (hp : 0≤h) (win : t+h≤D) (hc : 0<C)
    (decay : ∀ r ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ r≤C*(1+r)^(-((7:ℝ)/6)))
    (T : I → ComplexSlots J k) (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e)
    (c : Fin 2 → Bool) :
    cLength (read193 σ U h e c (propagateSlots U t (newTriple U T)))≤
      markDecay (t+h)*(freshCost ν g C*Real.sqrt (∑ i,cMass (T i))) := by
  have a := new_triple_mass193 hν hg he hs σ ht hp
    (new_leg_entry_bound hν hg he hs (add_nonneg ht hp) hc.le
      (fun r hr => decay r ⟨hr.1,hr.2.trans win⟩)) T e hit c
  have p := new_leg_cost_pos (ν:=ν) hg hc
  have q := reading_scale_pos ν
  have m := mark_decay_pos (add_nonneg ht hp)
  have z := Real.sqrt_le_sqrt a
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at z
  apply z.trans
  unfold freshCost
  rw [show readingScale ν ^ 3*(newLegCost ν g C*markDecay (t+h))*
    Real.sqrt (∑ i,cMass (T i))=markDecay (t+h)*
    (readingScale ν ^ 3*newLegCost ν g C*Real.sqrt (∑ i,cMass (T i))) by ring]

theorem delay193_cont {h : ℝ} (hp : 0≤h) :
    ContinuousOn (fun t => markDecay (t+h)) (Icc (0:ℝ) R) := by
  apply (mark_decay_cont (R+h)).comp (continuous_id.add continuous_const).continuousOn
  exact fun t ht => ⟨add_nonneg ht.1 hp,add_le_add_left ht.2 _⟩

/-- At least one new leg. Delay is kept even at the first layer.
Keeping the weight permits cutting the last time integral at D. -/
theorem fresh193 (σ : Sh) {D C h : ℝ} (hp : 0≤h) (win : R+h≤D) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (x : ComplexSlots J (k+1))
    (e : MarkLayout (k+3) (k+1)) (hit : touchesNew e) (c : Fin 2 → Bool) :
    size193 σ U h e c (layerIntegral U R w (rawRise U⁻¹ x))≤
      (∫ t,‖w t‖*markDecay (t+h) ∂μ)*(freshCost ν g C*layerSize x) := by
  let X := rawRise U⁻¹ x
  let f := fun t z => w t*read193 σ U h e c (propagateSlots U t X) z
  have fi (z) : Integrable (fun t => f t z) μ :=
    (weighted_cont_mem hw (propagated_read_cont193 σ U h e c X z)).integrable (by norm_num)
  let L := freshCost ν g C*cLength x
  have g₁ : ∀ᵐ t ∂μ,cLength (f t)≤‖w t‖*markDecay (t+h)*L := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [show f t=fun z => w t*read193 σ U h e c (propagateSlots U t X) z from rfl,
      length_mul,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((new_length193 hν hg he hs σ ht.1 hp
      (by linarith [ht.2] : t+h≤D) hc decay (complexMomentumSlice x) e hit c).trans ?_)
      (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (slice_mass_le x)) (fresh_cost_pos hg hc).le)
      (mark_decay_pos (add_nonneg ht.1 hp)).le
  have i : Integrable (fun t => ‖w t‖*markDecay (t+h)) μ :=
    IntegrableOn.mul_continuousOn (hw.integrable (by norm_num)).norm
      (delay193_cont hp) isCompact_Icc
  have b := length_integral_le fi (i.mul_const L) g₁
  rw [integral_mul_const] at b
  unfold size193 layerSize
  rw [show read193 σ U h e c (layerIntegral U R w X)=fun z => ∫ t,f t z ∂μ from
    funext (layer_read193 σ U hw X h e c),←mul_div_assoc,←mul_div_assoc]
  exact div_le_div_of_nonneg_right b (Real.sqrt_nonneg _)

end
end SlabHeat3D.EulerSum
