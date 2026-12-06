import SlabHeat3D.QuarticTimeIdentity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "B" => barePeriodic ν n M
local notation "F" => forwardCost ν 1
local notation "L" => (1+1/ν^2)
open scoped Interval

/-- The two unnormalised site sums in R5 (39)–(40), after passing
to the three nonnegative time increments. -/
def rawQuarticKernel (W H : Root) (t : ℝ) (z : ℝ × ℝ × ℝ) :=
  (recordTent t (z.1+(z.2.1+z.2.2)):ℂ)*
    quarticSiteSum (nativeTwoTime W H⁻¹ z.1)
      (instantRecord W z.2.1) (instantRecord W z.2.2)

def rawQuartic (W H : Root) (t : ℝ) :=
  ∫ s,rawQuarticKernel W H t s ∂quarticTimes t

theorem raw_quartic_identity {t : ℝ} (ht : 0<t) :
    Integrable (rawQuarticKernel U K t) (quarticTimes t) ∧
    rawQuartic U K t=(V:ℂ)*frequencyMean (recordInner U K) t := by
  have hv : (V:ℂ)≠0 := by exact_mod_cast (slab_volume_pos (n:=n) (M:=M)).ne'
  have e : rawQuarticKernel U K t=fun z =>
      (V:ℂ)*((recordTent t (z.1+(z.2.1+z.2.2)):ℂ)*quarticKernel U K z) := by
    funext z
    rw [rawQuarticKernel,quarticKernel,mixed_record_sum]
    field_simp
  obtain ⟨i,h⟩ := quartic_time_identity (n:=n) (M:=M) hν he hs ht
  rw [rawQuartic,e,integral_const_mul,←h]
  exact ⟨i.const_mul _,rfl⟩

/-- Return from the volume average to the original face area, including
both end layers of the slab. -/
theorem quartic_area_identity {a b : ℝ} (ha : 0<a) (hab : a≤b) (z : ℝ) :
    ((ε^2/area M:ℝ):ℂ)*(∫ t in a..b,(recordWeight z t:ℂ)*rawQuartic U K t)=
    ((ε^2*((n:ℝ)+1):ℝ):ℂ)*recordAverage z a b (recordInner U K) := by
  have e : (∫ t in a..b,(recordWeight z t:ℂ)*rawQuartic U K t)=
      (V:ℂ)*recordAverage z a b (recordInner U K) := by
    rw [recordAverage,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    dsimp only
    rw [(raw_quartic_identity hν he hs (ha.trans_le ht.1)).2]
    ring
  have h : 0<area M := by
    have := NeZero.pos M
    unfold area
    positivity
  have h' : (area M:ℂ)≠0 := by exact_mod_cast h.ne'
  rw [e,slabVolume]
  push_cast
  field_simp

end
end SlabHeat3D
