import SlabHeat3D.BarePolarRows
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

/-- A bound on the normalized wave L² norm at one fixed position. -/
def BareL2 (f : SlabWave → ℂ) (A : ℝ) : Prop :=
  ∃ p : MemLp f 2 waveLaw,‖p.toLp f‖≤A

variable {f g : SlabWave → ℂ} {A B : ℝ}

theorem bare_l2_mono (a : BareL2 f A) (b : A≤B) : BareL2 f B := by
  obtain ⟨p,h⟩ := a
  exact ⟨p,h.trans b⟩

theorem bare_l2_reverse (a : BareL2 f A) : BareL2 (fun k => f (-k)) A := by
  obtain ⟨p,h⟩ := a
  refine ⟨p.comp_measurePreserving reverse_wave_law,?_⟩
  rw [Lp.norm_toLp] at h ⊢
  exact (congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving (p:=2) p.aestronglyMeasurable reverse_wave_law)).le.trans h

theorem bare_l2_add (a : BareL2 f A) (b : BareL2 g B) :
    BareL2 (fun k => f k+g k) (A+B) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,i⟩ := b
  change BareL2 (f+g) _
  exact ⟨p.add q,by rw [MemLp.toLp_add p q]; exact (norm_add_le _ _).trans (add_le_add h i)⟩

theorem bare_l2_dom (a : BareL2 f A) (m : AEStronglyMeasurable g waveLaw)
    (b : ∀ k,‖g k‖≤‖f k‖) : BareL2 g A := by
  obtain ⟨p,h⟩ := a
  have e := Eventually.of_forall (f:=ae waveLaw) b
  refine ⟨p.of_le m e,?_⟩
  rw [Lp.norm_toLp] at h ⊢
  exact (ENNReal.toReal_mono p.eLpNorm_ne_top (eLpNorm_mono_ae e)).trans h

theorem bare_l2_times (a : BareL2 f A) (c : Continuous g) (p : 0≤B) (b : ∀ k,‖g k‖≤B) :
    BareL2 (fun k => f k*g k) (A*B) := by
  obtain ⟨u,h⟩ := a
  have z : BareL2 ((B:ℂ) • f) (A*B) := by
    refine ⟨u.const_smul _,?_⟩
    rw [MemLp.toLp_const_smul _ u,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p,mul_comm]
    exact mul_le_mul_of_nonneg_right h p
  apply bare_l2_dom z (u.aestronglyMeasurable.mul c.aestronglyMeasurable)
  intro k
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (b k) (norm_nonneg _)

theorem bare_l2_bounded (c : Continuous f) (p : 0≤A) (b : ∀ k,‖f k‖≤A) : BareL2 f A := by
  have z : BareL2 (fun _ => (A:ℂ)) A := by
    refine ⟨memLp_const _,?_⟩
    rw [Lp.norm_toLp,eLpNorm_const _ (by norm_num) (NeZero.ne waveLaw)]
    simp [abs_of_nonneg p]
  exact bare_l2_dom z c.aestronglyMeasurable (fun k => by simpa [abs_of_nonneg p] using b k)

theorem bare_l2_square {f : Fn} (a : BareL2 (fun k => f (X,k)) A) (s : Finset RelativeStep) :
    Real.sqrt (∑ z ∈ s,‖localCoefficient f X z‖^2)≤A := by
  obtain ⟨p,h⟩ := a
  simpa only [component_local p] using (component_square (p.toLp _) s).trans h

end
end SlabHeat3D
