import SlabHeat3D.FrameCellIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)
local notation "Ω" => PacketIndex n M × WaveCircle

def frameLabel (n M : ℕ) [NeZero M] (q : FrameSpace) (s : Bool) :
    PacketIndex n M × WaveCircle :=
  ((cellIndex (n+1) q.2.1,cellFace M q,s),q.1)

/-- The continuous carrier uses Haar probability. The two polarizations
are summed with counting measure, exactly as in the resolution of identity. -/
theorem frame_average_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E} (hf : Continuous f) :
    Integrable (fun q => ∑ s,f (frameLabel n M q s)) frameLaw ∧
    (∫ q,∑ s,f (frameLabel n M q s) ∂frameLaw)=
      (1/slabVolume n M) • (∫ v,f v ∂packetMeasure n M) := by
  have h : Integrable f (packetMeasure n M) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i (b : N) (p : Face M) (s : Bool) :
      Integrable (fun k => f ((b,p,s),k)) waveHaar :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have t := frame_cell_integral (n:=n) (M:=M) (fun a k => ∑ s,f ((a.1,a.2,s),k))
    (fun a => integrable_finset_sum _ (fun s _ => i a.1 a.2 s))
  refine ⟨t.1,t.2.trans ?_⟩
  unfold packetMeasure at h ⊢
  rw [integral_prod _ h,integral_count]
  simp only [Fintype.sum_prod_type]
  simp_rw [integral_finset_sum _ (fun s _ => i _ _ s)]

def normalizedHSSq (A : J → J → ℂ) :=
  (∑ a,cMass (A a))/slabVolume n M

def frameMass (u : N → ℂ) (A : J → J → ℂ) (q : FrameSpace) :=
  ∑ s,cMass (fun a => packetRow u (A a) (frameLabel n M q s))

theorem frame_mass_continuous (u : N → ℂ) (A : J → J → ℂ) :
    Continuous (fun z => cMass (fun a => packetRow u (A a) z)) :=
  continuous_finset_sum _ (fun a _ => (packet_row_cont u (A a)).norm.pow 2)

theorem frame_mass_integrable (u : N → ℂ) (A : J → J → ℂ) :
    Integrable (frameMass u A) frameLaw :=
  (frame_average_integral (frame_mass_continuous u A)).1

/-- normalizedHSSq is the squared HS norm divided by the number of sites. -/
theorem frame_mass_integral {u : N → ℂ} (hu : cMass u=1) (A : J → J → ℂ) :
    (∫ q,frameMass u A q ∂frameLaw)=normalizedHSSq A := by
  have t := (frame_average_integral (frame_mass_continuous u A)).2
  rw [smul_eq_mul,one_div,inv_mul_eq_div,packet_hs_average hu] at t
  exact t

end
end SlabHeat3D
