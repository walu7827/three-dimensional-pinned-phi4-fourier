import SlabHeat3D.Cut148Center
import SlabHeat3D.Cut148Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε

/-- R17 (148), the class with one propagated leg in the fourth cumulant.
The sum over the four differentiated rows and three partners already
includes every choice. There is no additional symmetry factor. -/
theorem same148_exact {A : Mat} (h : ReturnInput A) (L T ξ : ℝ) :
    piece148 U G (raw148 U A L T ξ) (connected148 U G 1)=
      wick152 U (same152 U G A L T ξ) := by
  funext x
  rw [piece148_ordered p a s,same152,wick148_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => eval148_center p a s _ (term148_mirror p a s h L T ξ j.1 j.2) x

/-- Undo the six-slot average only for the whole evaluated quadratic
coefficient. The incidence classes are then taken in the order of (130). -/
theorem quadratic148_exact {A : Mat} (h : ReturnInput A) (L T ξ : ℝ) :
    let X := raw148 U A L T ξ
    piece148 U G (cut148 U A L T ξ) (inside148 U G H)=
      wick152 U (same152 U G A L T ξ)+piece148 U G X (connected148 U G 2)+
      piece148 U G X (connected148 U G 3)+piece148 U G X (paired148 U G H) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  intro X
  exact (unaverage148 p a s A L T ξ (k:=2) (.inl rfl)).trans
    (by change piece148 U G X (inside148 U G H)=_
        rw [pieces148]
        simp only [X,same148_exact p a s h])

/-- The actual middle-window source from (148) with (152) inserted.
Both mixed fourth cumulants, both covariance differences in the paired
term, and the full quartic read are retained with their signs. -/
theorem r17_148_to_152 (hp : 0<ε) (hn : 0<n) {A : Mat} (h : ReturnInput A)
    {L T : ℝ} (l : 0≤L) (u : L≤T) (ξ : ℝ) :
    let X := raw148 U A L T ξ
    let Z := cut148 U A L T ξ
    let B := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
    let F := wick152 U (odd152 (collect152 fun v w y z => q152 U K Δ ε A v w y z L T ξ))
    let E := wick152 U (odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z L T ξ))
    let D := hartreePerturbation (hartreeProfile n M p zero_le_one a s)
    let r := truePair (n:=n) (M:=M) ν 1 ε F
    B (energyAppellTensor U H Z)=B (energyAppellTensor U G Z)+
      (B (energyAppellTensor U G (collect148 X (inside148 U G H) 4))+
        ((portPhase ξ T*r T-r 0)/(Vol:ℂ)-(ε:ℂ)*B (D F)+B E+
        B (piece148 U G X (connected148 U G 2))+B (piece148 U G X (connected148 U G 3))+
        B (piece148 U G X (paired148 U G H)))) := by
  intro X Z B F E D r
  have m (d) : piece148 U G X d ∈ phasePolys n M 2 :=
    wick_tensor_mem U G (collect148 X d 2)
  have w := wick152_poly p a s (same152 U G A L T ξ)
  have f : ReadsPolys 2 B := oscillatory_reads p a hn (l.trans u) ξ
  refine (source148_change p a s h hn l (l.trans u) ξ).trans ?_
  apply congrArg (B (energyAppellTensor U G Z) + ·)
  change B (energyAppellTensor U G (collect148 (cut148 U A L T ξ) (inside148 U G H) 4))+
    B (piece148 U G (cut148 U A L T ξ) (inside148 U G H))=_
  rw [unaverage148 p a s A L T ξ (k:=4) (.inr rfl),quadratic148_exact p a s h]
  have g := Submodule.add_mem _ w (m (connected148 U G 2))
  have j := Submodule.add_mem _ g (m (connected148 U G 3))
  rw [f.add j (m _),f.add g (m _),f.add w (m _)]
  have e := r17_152_source p a s hp hn A l u ξ
  change B (wick152 U (same152 U G A L T ξ))=(portPhase ξ T*r T-r 0)/(Vol:ℂ)-(ε:ℂ)*B (D F)+B E at e
  rw [e]

end
end SlabHeat3D.EulerSum
