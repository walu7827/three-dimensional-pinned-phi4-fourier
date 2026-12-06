import SlabHeat3D.FaceFourierRecovery
import SlabHeat3D.PortPair
import Mathlib.Analysis.Fourier.AddCircle
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

namespace PacketTopology
scoped instance waveTopology (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
scoped instance waveDiscrete (m : ℕ) : DiscreteTopology (ZMod m) := discreteTopology_bot _
end PacketTopology
open PacketTopology

abbrev WaveCircle := AddCircle (2*π)
abbrev PacketIndex (n M : ℕ) := Fin (n+1) × Face M × Bool

namespace PacketTopology
scoped instance wavePeriod : Fact (0<2*π) := ⟨by positivity⟩
end PacketTopology
def waveHaar : Measure WaveCircle := AddCircle.haarAddCircle
instance waveProbability : IsProbabilityMeasure waveHaar := by unfold waveHaar; infer_instance

/-- Counting measure on centres, transverse frequencies and both
polarizations. Only the continuous normal frequency is Haar averaged. -/
def packetMeasure (n M : ℕ) : Measure (PacketIndex n M × WaveCircle) :=
  Measure.count.prod waveHaar

variable {n M : ℕ} [NeZero M]
instance packetFinite : IsFiniteMeasure (packetMeasure n M) := by unfold packetMeasure; infer_instance

local notation "N" => Fin (n+1)

theorem normal_carrier (r : N) (x : ℝ) :
    fourier (r.val:ℤ) (x : WaveCircle)=Complex.exp ((r.val:ℂ)*x*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have p : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem normal_haar_pair (r l : N) :
    (∫ k : WaveCircle,fourier (r.val:ℤ) k*conj (fourier (l.val:ℤ) k) ∂waveHaar)=
      if r=l then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_fourier (T:=2*π)) (l.val:ℤ) (r.val:ℤ)
  rw [ContinuousMap.inner_toLp AddCircle.haarAddCircle (fourier _) (fourier _)] at h
  simpa [waveHaar,Fin.val_inj,eq_comm] using h

/-- The synthesis wave uses the opposite phase to the forward face
transform and the factor 1/M for a face with M² sites. -/
def transverseWave (p a : Face M) := faceCharacter p (-a)/(M:ℂ)

theorem transverse_pair (a b : Face M) :
    (∑ p,transverseWave p a*conj (transverseWave p b))=if a=b then 1 else 0 := by
  have e (p : Face M) : conj (faceCharacter p (-b))=faceCharacter p b := by
    unfold faceCharacter
    rw [←AddChar.map_neg_eq_conj]
    congr 1
    simp only [Prod.fst_neg,Prod.snd_neg]
    ring
  simp only [transverseWave,map_div₀,e,map_natCast,div_mul_div_comm,←face_character_add,←sum_div,
    face_character_orthogonality,neg_add_eq_zero]
  have h : (M:ℂ)≠0 := by exact_mod_cast NeZero.ne M
  split <;> simp_all [sq,eq_comm]

/-- R6 e_s=(1,-is)/√2, with true denoting the positive branch.
The second Boolean selects momentum. -/
def energyPolar (s momentum : Bool) : ℂ :=
  (if momentum then (if s then -Complex.I else Complex.I) else 1)/(Real.sqrt 2:ℂ)

theorem polar_pair (a b : Bool) :
    (∑ s,energyPolar s a*conj (energyPolar s b))=if a=b then 1 else 0 := by
  have e : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ)≤2 by norm_num)
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool,energyPolar,Bool.false_eq_true,if_false,if_true,map_div₀,
      Complex.conj_ofReal,map_one,map_neg,Complex.conj_I,div_mul_div_comm,e,neg_neg] <;>
    norm_num [Complex.I_mul_I] <;> ring

end
end SlabHeat3D
