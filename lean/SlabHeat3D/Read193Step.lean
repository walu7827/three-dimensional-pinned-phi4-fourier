import SlabHeat3D.Read193FreshTime
import SlabHeat3D.Read193OldTime
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k d l : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- R22 (193) for a specified choice of labels. The square integral
uses exactly the preceding reading, with both marks moved past the
differentiated leg. Taking maxima can only enlarge this bound. -/
theorem step193 (σ : Sh) (hn : 0<n) (hr : 0<R) {C D h : ℝ}
    (hp : 0≤h) (win : R+h≤D) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) D,positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    {w : ℝ → ℂ} (hw : MemLp w 2 μ) (unit : ∀ᵐ t ∂μ,‖w t‖≤1)
    (x : ComplexSlots J (k+1)) (b : Fin (k+1))
    (e : MarkLayout (k+3) (k+1)) (c : Fin 2 → Bool) :
    let y := (Real.sqrt n : ℂ)⁻¹ • layerIntegral U R w (rise191 U x b)
    let z := Real.sqrt n*size193 σ U h e c y
    (touchesNew e → z≤(∫ t,markDecay (t+h) ∂μ)*(freshCost ν g C*layerSize x)) ∧
    (¬touchesNew e → ∃ f : MarkLayout (k+1) (k-2+1),
      z≤threeCost ν C*Real.sqrt (∫ t,size193 σ U (t+h) f c x ^ 2 ∂μ)) := by
  let q := Equiv.swap 0 b
  let X := x ∘ slotPerm q
  have eq : rise191 U x b=(-1:ℂ) • rawRise U⁻¹ X := by simp [rise191,X,q]
  have sn : 0<Real.sqrt n := by positivity
  dsimp only
  rw [size193_smul,eq,layer_smul U hw,size193_smul,norm_neg,norm_one,one_mul,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sn,mul_inv_cancel_left₀ sn.ne']
  constructor
  · intro hit
    have p : layerSize X=layerSize x :=
      congrArg (fun r => Real.sqrt r/Real.sqrt V)
        ((slotPerm q).sum_comp (fun i => ‖x i‖^2))
    have t := fresh193 hν hg he hs σ hp win hc decay hw X e hit c
    rw [p] at t
    refine t.trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (fresh_cost_pos hg hc).le (layer_size_nonneg x)))
    apply integral_mono_ae
      (IntegrableOn.mul_continuousOn (hw.integrable (by norm_num)).norm
        (delay193_cont hp) isCompact_Icc)
      ((delay193_cont hp).integrableOn_compact isCompact_Icc)
    filter_upwards [unit,ae_restrict_mem measurableSet_Icc] with t u ht
    exact mul_le_of_le_one_left (mark_decay_pos (add_nonneg ht.1 hp)).le u
  · intro old
    obtain ⟨f,eq⟩ := match_old_layout e old
    refine ⟨(skipMark f).trans q.symm,?_⟩
    unfold size193
    rw [same_marks_length193 σ U h _ _ _ eq]
    exact old193 hν hg he hs σ hr hc.le
      (fun t ht => decay t ⟨ht.1,by linarith [ht.2]⟩) hw unit f c X

end
end SlabHeat3D.EulerSum
