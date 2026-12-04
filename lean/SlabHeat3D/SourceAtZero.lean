import SlabHeat3D.MomentumWindow
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε

omit [NeZero M] in
theorem heat_site_injective (hn : 0<n) : Function.Injective (heatSite (n:=n) (M:=M)) := by
  have e : Fin.last n ≠ (0 : Fin (n+1)) := by
    intro h
    have k := congrArg Fin.val h
    change n=0 at k
    omega
  rintro ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d <;> simp [heatSite,left,right,e,Ne.symm e]

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

omit hn in
theorem initial_variation (d b : Site n M) (z : Ω) :
    pairedVariation ν g ε 0 d b z=if d=b then 1 else 0 := by
  have a : terminalP (n:=n) (M:=M) ν g ε 0 d=fun w => w.1.2 d := by
    funext w
    simp [terminalP,microPath,preparedState_zero hν hg he]
  have e : momentumJ ν g ε 0 d b=fun _ => if d=b then 1 else 0 := by
    funext w
    rw [momentumJ,a,sampleD,momentumD]
    change fderiv ℝ (siteP d) w.1 (momentumDirection b)=_
    rw [(siteP d).fderiv]
    change (Pi.single b 1 : Field n M) d=_
    simp [Pi.single_apply]
  simp only [pairedVariation,momentumZ,e,sampleD,momentumD]
  split <;> norm_num

theorem variation_zero : variationCorrelation n M ν g ε 0=1 := by
  letI := prepared_probability (n:=n) (M:=M) hν hg he
  have i := heat_site_injective (M:=M) hn
  have a (b : BathPort M) :
      (∑ d : BathPort M, bathParity b*bathParity d*
        (∫ z, pairedVariation ν g ε 0 (heatSite d) (heatSite b) z ∂μ₀))=1 := by
    simp_rw [initial_variation hν hg he,i.eq_iff]
    simp [mul_ite,bathParity]
    split <;> norm_num
  unfold variationCorrelation
  simp_rw [a]
  have hm := NeZero.pos M
  have p : 0<2*area M := by unfold area; positivity
  rw [div_eq_one_iff_eq p.ne']
  simp [BathPort,Face,area,pow_two]


end
end SlabHeat3D
