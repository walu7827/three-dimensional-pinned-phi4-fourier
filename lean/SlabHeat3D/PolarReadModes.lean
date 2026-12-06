import SlabHeat3D.BareFrozenCommutator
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

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

def PolarCharacters (Q : ι → SlabMode) : Prop :=
  ∀ a,∃ p : ℤ,∃ c : ℂ,∀ y,(Q a).coeff y=c*fourier p (unitAngle y)

theorem polar_read_modes (Q : ι → SlabMode) (h : PolarCharacters Q) :
    ∃ T : ι → ScalarMode,scalarPolynomial T=barePolarRead (slabSymbol Q) true := by
  unfold PolarCharacters at h
  choose p c e using h
  let T := fun a => ScalarMode.mk
    (conj (energyPolar true (Q a).output)*c a*energyPolar true (Q a).input)
    (p a) (Q a).normal (Q a).first (Q a).second
  refine ⟨T,?_⟩
  funext x
  have v : barePolarRead (slabSymbol Q) true x=
      ∑ a,barePolarRead (modeSymbol (Q a)) true x := by
    simp only [barePolarRead,slabSymbol,mul_sum,sum_mul]
    rw [sum_comm (s:=univ (α:=ι))]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [v,scalarPolynomial]
  apply sum_congr rfl
  intro a _
  simp [barePolarRead,modeSymbol,mul_ite,ite_mul,modeValue,e,scalarModeValue,T,modePhase]
  ring

omit [Fintype ι] in
theorem polar_branch_characters (T : ι → ScalarMode) :
    PolarCharacters (branchPolynomial T) := by
  rintro ⟨s,l,i,j⟩
  refine ⟨(T l).position,(T l).weight*energyPolar s i*conj (energyPolar s j),fun x => ?_⟩
  simp only [branchPolynomial,polarMode]
  ring

omit [Fintype ι] in
theorem polar_mirror_characters (Q : ι → SlabMode) (h : PolarCharacters Q) :
    PolarCharacters (oddMirrorMode ∘ Q) := by
  intro a
  obtain ⟨p,c,e⟩ := h a
  refine ⟨-p,-c,fun x => ?_⟩
  simp only [Function.comp_apply,oddMirrorMode,e,unit_angle_reverse,neg_mul]
  rw [fourier_apply,fourier_apply,smul_neg,neg_smul]

open private mode_entry from SlabHeat3D.PolarModePhase

theorem polar_mirror_near (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hm : Tendsto m atTop atTop)
    (Q : ι → SlabMode) (h : PolarCharacters Q) :
    HSNear (fun n i j => -slabQuantize (n:=n) (M:=m n) Q (packetMirror i) (packetMirror j))
      (fun _ => slabQuantize (oddMirrorMode ∘ Q)) := by
  simp only [slabQuantize,←sum_neg_distrib]
  refine hs_near_sum univ
    (fun a n i j => -modeMatrix (n:=n) (M:=m n) (Q a) (packetMirror i) (packetMirror j))
    (fun a n => modeMatrix (n:=n) (M:=m n) (oddMirrorMode (Q a))) ?_
  intro a
  obtain ⟨p,c,e⟩ := h a
  have b (n : ℕ) (i j : E n) :
      -modeMatrix (Q a) (packetMirror i) (packetMirror j)=
        rowPhase p (-1) n*modeMatrix (oddMirrorMode (Q a)) i j := by
    rw [mode_entry,mode_entry,if_congr (mirror_mode_support _ _ _) rfl rfl]
    split
    · rw [(mirror_index_read i).2]
      change -(Q a).coeff (rowPosition (packetSite i).1.rev)=_
      simp only [oddMirrorMode,e,row_character_mirror]
      ring
    · simp
  simp_rw [b]
  exact phase_mode_near g hg hm _ (row_phase_limit _ _)

end
end SlabHeat3D
