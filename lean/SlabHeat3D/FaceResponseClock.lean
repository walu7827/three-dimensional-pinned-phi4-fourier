import SlabHeat3D.FacePairRead
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "μ" => cellLaw.prod waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ δ B z : ℝ}

/-- A₃ ϑ h₀ in the normalization dX dk of (117). -/
def faceDrive (p : 0<ν) (ℓ r : ℝ) := jointCollision p (forwardCumulative ν ℓ r)

theorem face_drive_meas (p : 0<ν) (ℓ : ℝ) : StronglyMeasurable (faceDrive p ℓ) :=
  (jointCollision p).continuous.comp_stronglyMeasurable (forward_cumulative_strong p ℓ)

theorem face_drive_bound (p : 0<ν) (ℓ r : ℝ) :
    ‖faceDrive p ℓ r‖≤‖jointCollision p‖*(1/2) :=
  ((jointCollision p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (forward_cumulative_bound p ℓ r) (norm_nonneg _))

theorem face_drive_parity (p : 0<ν) (ℓ r : ℝ) : faceDrive p ℓ r ∈ slabParity := by
  apply Submodule.starProjection_eq_self_iff.mp
  rw [faceDrive,project_collision,Submodule.starProjection_eq_self_iff.mpr
    (forward_cumulative_parity p ℓ r)]

private theorem frequency_swap (ℓ T : ℝ) {w : ℝ → ℂ} (i : Integrable w)
    {Z v : ℝ → H} (c : Continuous Z) (k : ∃ C : ℝ,0≤C ∧ ∀ η,‖Z η‖≤C)
    (d : Continuous v) :
    (∫ η,w η*(∫ b in Ioc 0 T,portPhase (η/ℓ) b*responsePair (Z η) (v b)))=
      ∫ b in Ioc 0 T,∫ η,w η*portPhase (η/ℓ) b*responsePair (Z η) (v b) := by
  obtain ⟨C,_,e⟩ := k
  let F := fun η b => w η*(portPhase (η/ℓ) b*responsePair (Z η) (v b))
  have t : Continuous (fun x : ℝ × ℝ => portPhase (x.1/ℓ) x.2*responsePair (Z x.1) (v x.2)) :=
    Continuous.mul (by unfold portPhase; fun_prop)
      (response_pair_cont.comp ((c.comp continuous_fst).prodMk (d.comp continuous_snd)))
  have j : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc 0 T))) := by
    apply (i.norm.mul_prod ((d.norm.integrableOn_Ioc (a:=0) (b:=T)).const_mul C)).mono'
    · exact (i.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul t.aestronglyMeasurable
    · apply ae_of_all
      rintro ⟨η,b⟩
      change ‖w η*(portPhase (η/ℓ) b*responsePair (Z η) (v b))‖≤_
      rw [norm_mul,norm_mul,port_phase_unit,one_mul]
      exact mul_le_mul_of_nonneg_left ((response_pair_bound _ _).trans
        (mul_le_mul_of_nonneg_right (e η) (norm_nonneg _))) (norm_nonneg _)
  simpa only [F,integral_const_mul,mul_assoc] using integral_integral_swap (f:=F) j

/-- First integrate η on the fixed slab. The derivative and the
cumulative forward hits now share a single time kernel. -/
theorem face_response_clock (p : 0<ν) (hl : 0<ℓ) (n : ℕ) (hz : 0≤z) (hd : 0<δ)
    (hB : δ≤B) {Z v : ℝ → H} (c : Continuous Z) (k : ∃ C : ℝ,0≤C ∧ ∀ η,‖Z η‖≤C)
    (action : ∀ η,BarePositionAction ν p (fun x => faceImpactSymbol ν ℓ η ℓ x true) (Z η))
    (d : Continuous v) :
    (∫ η,faceAngularDensity n z δ B η*responseTransform ℓ B η v (Z η))=
      ∫ r in Ioc 0 (ℓ*B),∫ b in Ioc 0 (ℓ*B),
        faceTail ℓ (z*n) δ B (b+r)*responsePair (faceDrive p ℓ r) (v b) := by
  let m := volume.restrict (Ioc 0 (ℓ*B))
  let F := fun b r => faceTail ℓ (z*n) δ B (b+r)*responsePair (faceDrive p ℓ r) (v b)
  have j : Integrable (Function.uncurry F) (m.prod m) := by
    let C := ∫ h in Ioc δ B,‖tentSlope ℓ (z*n) h‖
    have u : Integrable (faceDrive p ℓ) m :=
      (integrable_const _).mono' (face_drive_meas p ℓ).aestronglyMeasurable
        (ae_of_all _ (face_drive_bound p ℓ))
    have w : Integrable v m := d.integrableOn_Ioc
    apply ((w.norm.mul_prod u.norm).const_mul C).mono'
    · exact (((face_tail_meas ..).comp (measurable_fst.add measurable_snd)).stronglyMeasurable.mul
        (response_pair_cont.comp_stronglyMeasurable
          (((face_drive_meas p ℓ).comp_measurable measurable_snd).prodMk
            (d.comp continuous_fst).stronglyMeasurable))).aestronglyMeasurable
    · apply ae_of_all
      rintro ⟨b,r⟩
      change ‖F b r‖≤C*(‖v b‖*‖faceDrive p ℓ r‖)
      rw [mul_comm ‖v b‖]
      unfold F
      rw [norm_mul]
      exact mul_le_mul (face_tail_bound ..) (response_pair_bound _ _) (norm_nonneg _)
        (integral_nonneg fun _ => norm_nonneg _)
  unfold responseTransform
  rw [frequency_swap ℓ _ (face_angular_integrable n hz hd hB) c k d]
  refine Eq.trans ?_ (integral_integral_swap (f:=F) j)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
  rw [face_pair_read p hl n hz hd hB hb.1.le action]
  simp only [F,faceDrive,add_comm b]

end
end SlabHeat3D
