import SlabHeat3D.AppellInternal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Ph" => Phase n M

local notation "Six" => Fin 6 → J
local notation "Legs" => Finset (Fin 6)
local notation "Y" => fun (u : Six) i x => energyChart U x (u i)

def ratioBlock148 (V : Root) (μ ρ : Measure Ph) (u : Six) :=
  let F := fun i x => energyChart V x (u i)
  momentRatio148 (labelMoment μ F) (labelMoment ρ F)

def pair148 (V : Root) (μ ρ : Measure Ph) (u : Six) (b : Legs) :=
  let F := fun i x => energyChart V x (u i)
  labelMoment μ F b-labelMoment ρ F b

/-- The internal set has size two or four. For four labels the least
one selects the first pair, leaving the other pair unordered with it. -/
def inside148 (V : Root) (μ ρ : Measure Ph) (u : Six) (b : Legs) :=
  if b.card=2 then pair148 V μ ρ u b
  else if h : b.Nonempty then
    jointCumulant μ (fun i x => energyChart V x (u i)) b+
      double148 (pair148 V μ ρ u) b (b.min' h)
  else 0

theorem pair148_entry (V : Root) (μ ρ : Measure Ph) (u : Six) {i j : Fin 6} (h : i≠j) :
    pair148 V μ ρ u {i,j}=
      (∫ x,energyChart V x (u i)*energyChart V x (u j) ∂μ)-
        ∫ x,energyChart V x (u i)*energyChart V x (u j) ∂ρ := by
  simp [pair148,labelMoment,h]

/-- The log of the ratio has the covariance difference on pairs,
the true connected block above two, and zero on odd sets. -/
theorem physical148_blocks (u : Six) :
    ratioBlock148 U G H u ∅=1 ∧
    (∀ b : Legs,Odd b.card → ratioBlock148 U G H u b=0) ∧
    ∀ b : Legs,b.card=2 ∨ b.card=4 → ratioBlock148 U G H u b=inside148 U G H u b := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  letI := harmonic_probability (n:=n) (M:=M) p zero_le_one a s
  let f := labelMoment G (Y u)
  let g := labelMoment H (Y u)
  have z : f ∅=1 := by simp [f,labelMoment]
  have w : g ∅=1 := by simp [g,labelMoment]
  have one := ratio148_unit z w
  have oddG (b : Legs) (o : Odd b.card) : partitionCumulant f b=0 :=
    gibbs_linear_odd (fun i => energyLeg U (u i)) b o
  have gauss (b : Legs) (v : b.Nonempty) (t : b.card≠2) : partitionCumulant g b=0 :=
    harmonic_nonpair_zero p zero_le_one a s (fun i => energyLeg U (u i)) b v t
  have odd (b : Legs) (o : Odd b.card) : partitionCumulant (momentRatio148 f g) b=0 := by
    have q := Nat.odd_iff.mp o
    have v := card_pos.mp (show 0<b.card by omega)
    rw [ratio148_log z w v,oddG b o,gauss b v (by omega),sub_self]
  have pair (b : Legs) (t : b.card=2) : momentRatio148 f g b=pair148 U G H u b := by
    rw [←pair_log_of_singleton_zero _ one (fun c h => odd c (by rw [h]; decide)) t,
      ratio148_log z w (card_pos.mp (by omega)),
      pair_log_of_singleton_zero f z (fun c h => oddG c (by rw [h]; decide)) t,
      pair_log_of_singleton_zero g w (fun c h => gauss c (card_pos.mp (by omega)) (by omega)) t]
    rfl
  refine ⟨one,ratio148_odd one odd,?_⟩
  intro b t
  rcases t with t|t
  · rw [inside148,if_pos t]
    exact pair b t
  have v := card_pos.mp (show 0<b.card by omega)
  rw [inside148,if_neg (by omega : b.card≠2),dif_pos v]
  have e := ratio148_four one odd pair t (b.min'_mem v)
  rw [ratio148_log z w v,gauss b v (by omega),sub_zero] at e
  exact e

end
end SlabHeat3D.EulerSum
