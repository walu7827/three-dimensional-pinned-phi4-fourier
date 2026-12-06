import SlabHeat3D.FejerMass
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

/-- Unit mass and a vanishing mean squared character distance. -/
structure FejerWeight {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K D : α → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ x,0≤K x
  integrable : Integrable K μ
  mass : (∫ x,K x ∂μ)=1
  moment : Integrable (fun x => K x*D x) μ
  small : (∫ x,K x*D x ∂μ)≤b

theorem FejerWeight.prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {K D : α → ℝ} {L E : β → ℝ} {b c : ℝ}
    (h : FejerWeight μ K D b) (g : FejerWeight ν L E c) :
    FejerWeight (μ.prod ν) (fun p => K p.1*L p.2) (fun p => D p.1+E p.2) (b+c) := by
  refine ⟨fun p => mul_nonneg (h.nonneg _) (g.nonneg _),h.integrable.mul_prod g.integrable,
    by rw [integral_prod_mul,h.mass,g.mass,one_mul],?_,?_⟩
  · have u := (h.moment.mul_prod g.integrable).add (h.integrable.mul_prod g.moment)
    exact u.congr (Eventually.of_forall fun p => by simp only [Pi.add_apply]; ring)
  · simp_rw [show ∀ p : α × β,K p.1*L p.2*(D p.1+E p.2)=
        K p.1*D p.1*L p.2+K p.1*(L p.2*E p.2) from fun _ => by ring]
    rw [integral_add (h.moment.mul_prod g.integrable) (h.integrable.mul_prod g.moment),
      integral_prod_mul (fun x => K x*D x) L,integral_prod_mul K (fun y => L y*E y),h.mass,g.mass,mul_one,one_mul]
    exact add_le_add h.small g.small

theorem wave_fejer_weight (n : ℕ) (x : WaveCircle) :
    FejerWeight waveHaar (fejerKernel n x) (chordSq x) (4/((n:ℝ)+1)) := by
  have i := wave_cont_integrable ((fejer_cont n x).mul (chord_sq_cont x))
  refine ⟨fejer_nonneg n x,wave_cont_integrable (fejer_cont n x),fejer_mass n x,i,?_⟩
  exact (integral_mono i (integrable_const _) (fejer_chord n x)).trans_eq (by simp)

theorem cell_fejer_weight (n : ℕ) (x : WaveCircle) :
    FejerWeight cellLaw (fun t => fejerKernel n x (unitAngle t))
      (fun t => chordSq x (unitAngle t)) (4/((n:ℝ)+1)) := by
  have i {f : ℝ → ℝ} (c : Continuous f) : Integrable f cellLaw :=
    (c.integrableOn_Icc (a:=0) (b:=1)).mono_set Ico_subset_Icc_self
  have h := wave_fejer_weight n x
  exact ⟨fun _ => h.nonneg _,i ((fejer_cont n x).comp unit_angle_cont),
    (cell_wave_integral _).trans h.mass,
    i (((fejer_cont n x).mul (chord_sq_cont x)).comp unit_angle_cont),
    (cell_wave_integral (fun y => fejerKernel n x y*chordSq x y)).trans_le h.small⟩

def frameKernel (n : ℕ) (x : PacketPoint) (t : FrameSpace) :=
  fejerKernel n x.2.1 t.1*(fejerKernel n (unitAngle x.1) (unitAngle t.2.1)*
    (fejerKernel n x.2.2.1 (unitAngle t.2.2.1)*fejerKernel n x.2.2.2 (unitAngle t.2.2.2)))

def packetChord (x y : PacketPoint) :=
  chordSq x.2.1 y.2.1+(chordSq (unitAngle x.1) (unitAngle y.1)+
    (chordSq x.2.2.1 y.2.2.1+chordSq x.2.2.2 y.2.2.2))

theorem frame_fejer_weight (n : ℕ) (x : PacketPoint) :
    FejerWeight frameLaw (frameKernel n x) (fun t => packetChord x (framePoint t))
      (16/((n:ℝ)+1)) := by
  have h := (wave_fejer_weight n x.2.1).prod ((cell_fejer_weight n (unitAngle x.1)).prod
    ((cell_fejer_weight n x.2.2.1).prod (cell_fejer_weight n x.2.2.2)))
  rw [show 16/((n:ℝ)+1)=4/(n+1)+(4/(n+1)+(4/(n+1)+4/(n+1))) by ring]
  exact h

end
end SlabHeat3D
