import SlabHeat3D.LabelledSixth
import SlabHeat3D.WickHessianIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
    (hν : 0<ν) (hn : 0<n)
local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ
variable {A B H L G : ℝ} (x : InputBoard ν A H n M) (c : InputClock B L)
local notation "W" => hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) x.he x.hs

/-- Insert the four labelled choices of (130) into the full source of (181).
F is indexed by microscopic frequency. -/
def labelledDensity (F : ℝ → Quad) (t : ℝ) :=
  ∫ η,c.b η*(portPhase (η/n) t*sourceRead ν 1 x.ε (B*n) (η/n)
    (energyAppellTensor W (gibbs n M ν 1 x.ε) (symSlots (labelledSixth W (F (η/n)) t))))

theorem labelled_density_eq {K : ℝ → ComplexSlots J 2} (F : ℝ → Quad)
    (sym : ∀ ξ a b,F ξ a b=F ξ b a) (e : ∀ η,K η=halfSlots (F (η/n))) :
    signedTimeDensity hν (by norm_num : (0:ℝ)≤1) x.he x.hs c.b K (B*n)=
      labelledDensity hν x c F := by
  funext t
  apply integral_congr_ae
  filter_upwards with η
  rw [densitySlice,e,labelled_sixth_eq _ (sym _)]

theorem face_density_labelled :
    (faceDensityInput hν x c).density hν=labelledDensity hν x c (faceHessian W) := by
  apply labelled_density_eq hν x c _ (face_hessian_symmetric W)
  intro η
  change frequencyInput n M (Ioi 0) (fun t => halfSlots (faceTimeHessian W t)) η=_
  rw [frequency_half_slots,integrated_face]

include hn in
theorem bulk_density_labelled (hb : 0≤B) (F : Quad) (sym : ∀ a b,F a b=F b a)
    (gp : 0≤G) (op : PairBound F G) :
    (bulkDensityInput hν x c hn hb F gp op).density hν=labelledDensity hν x c (bulkHessian W F B) := by
  apply labelled_density_eq hν x c _ (bulk_hessian_symmetric sym W B)
  exact frequency_half_slots (Ioc 0 (B*n)) (bulkTimeHessian W F)

end
end SlabHeat3D
