import SlabHeat3D.Parts152Return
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
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Δ" => gap149 U ν ε
open Matrix

theorem wick152_poly (X : Mat) : wick152 U X ∈ phasePolys n M 2 := by
  let f := halfSlots (hessian152 U X)
  have e : wick152 U X=∑ i,f i •
      (fun x => (energyAppell U (referenceGibbs U) i x:ℂ)) := by
    funext x
    simp only [wick152,fourthWick,energyAppellTensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,f]
  rw [e]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (wick_label_poly p a s i))

/-- R17 §4 on the actual source, keeping its terminal phase and the
Hartree perturbation. The two ordered errors and endpoints stay in E. -/
theorem r17_152_source (hp : 0<ε) (hn : 0<n) (A : Mat)
    {L T : ℝ} (l : 0≤L) (u : L≤T) (ξ : ℝ) :
    let R := sourceRead (n:=n) (M:=M) ν 1 ε T ξ
    let F := wick152 U (odd152 (collect152 fun v w y z => q152 U K Δ ε A v w y z L T ξ))
    let E := wick152 U (odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z L T ξ))
    let H := hartreePerturbation (hartreeProfile n M p zero_le_one a s)
    let r := truePair (n:=n) (M:=M) ν 1 ε F
    R (wick152 U (same152 U (gibbs n M ν 1 ε) A L T ξ))=
      (portPhase ξ T*r T-r 0)/(Vol:ℂ)-(ε:ℂ)*R (H F)+R E := by
  intro R F E H r
  let Q := odd152 (collect152 fun v w y z => q152 U K Δ ε A v w y z L T ξ)
  let X := odd152 (collect152 fun v w y z => error152 U K Δ ε A v w y z L T ξ)
  have h : ReadsPolys 2 R := oscillatory_reads p a hn (l.trans u) ξ
  have j : R (wick152 U (generator152 U Q))=
      (portPhase ξ T*r T-r 0)/(Vol:ℂ)-((ξ:ℂ)*Complex.I)*R F-(ε:ℂ)*R (H F) := by
    rw [wick152,hessian152_generator]
    exact polar_wick_balance p a s hn (l.trans u) ξ (hessian152 U Q)
  have e := r17_152_identity p a s hp A u ξ
  change same152 U (gibbs n M ν 1 ε) A L T ξ=
    generator152 U Q+((ξ:ℂ)*Complex.I) • Q+X at e
  rw [e,wick152_add,h.add (wick152_poly p a s _) (wick152_poly p a s X),
    wick152_add,wick152_scale,
    h.add (wick152_poly p a s _) (Submodule.smul_mem _ _ (wick152_poly p a s Q)),
    h.scale (wick152_poly p a s Q),j]
  change _-_*R F- _ + _*R F + R E=_
  ring

end
end SlabHeat3D.EulerSum
