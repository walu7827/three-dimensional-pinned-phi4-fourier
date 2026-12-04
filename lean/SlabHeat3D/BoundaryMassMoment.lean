import SlabHeat3D.BulkRootBounds
import SlabHeat3D.CutoffScatteringAmplitudes
import SlabHeat3D.ThresholdTransferBounds
import Mathlib.Analysis.SpecificLimits.Normed
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section

theorem exponential_first_moment_prefix {α : ℝ} (ha : 0<α) (j : ℕ) :
    (∑ r ∈ range j,(1+(r:ℝ))*Real.exp (-α*(r:ℝ)))≤1/(1-Real.exp (-α))^2 := by
  let q := Real.exp (-α)
  have h : ‖q‖<1 := by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have sum : HasSum (fun r : ℕ => (1+(r:ℝ))*q^r) (1/(1-q)^2) := by
    simpa [add_comm] using hasSum_choose_mul_geometric_of_norm_lt_one 1 h
  have eq (r : ℕ) : Real.exp (-α*(r:ℝ))=q^r := by rw [mul_comm,Real.exp_nat_mul]
  simp_rw [eq]; rw [←sum.tsum_eq]
  exact sum.summable.sum_le_tsum _ (fun r _ => mul_nonneg (by positivity) (pow_nonneg (Real.exp_pos _).le _))

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (show (0:ℝ)≤1 by norm_num)

def openLayerContrast (n M : ℕ) [NeZero M] :=
  layerContrast ε (periodicHartreeValue hν hg hε n M hs) (fun l : Fin (n+1) => hartreeProfile n M hν hg hε hs (l,0))

theorem physical_left_coefficient_difference {n M : ℕ} [NeZero M] (k : Face M) (z ρ : ℂ)
    (disp : bulkRelation (normalBackground ν ε (periodicHartreeValue hν hg hε n M hs) k) z ρ)
    {r : ℕ} (hr : r≤n/5) :
    normalCoefficient ν ε (cutoffLayers n M hν hg hε hs (n/5)) k z r-(ρ+ρ⁻¹)=openLayerContrast hν hε hs n M r := by
  have rn : r≤n := by omega
  rw [bulk_coefficient_difference _ _ _ _ _ _ _ disp rn]
  let l : Fin (n+1) := ⟨r,Nat.lt_succ_of_le rn⟩
  have dep : endDepth l≤n/5 := (min_le_left r (n-r)).trans hr
  simp only [openLayerContrast,layerContrast,dif_pos rn]
  unfold cutoffLayers cutoffProfile; rw [if_pos dep]

theorem physical_weighted_layer_mass {ν e : ℝ} (hn : 0<ν) (hs : 3*e<ν^4) :
    ∃ H : ℝ,0<H ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (he : ε≤e),
      weightedLayerMass (openLayerContrast hn hε (lt_of_le_of_lt (by linarith) hs) n M) (n/5+1)≤H*ε := by
  obtain ⟨α,ha,C,hC,loc⟩ := physical_hartree_boundary_layer hn hg hs
  let J := 1/(1-Real.exp (-α))^2
  have hJ : 0≤J := by dsimp only [J]; positivity
  refine ⟨1+C*J,by positivity,?_⟩; intro n M inst ε hε he
  let V := openLayerContrast hn hε (lt_of_le_of_lt (by linarith only [he]) hs) n M
  have b (r : ℕ) (hr : r ∈ range (n/5+1)) : ‖V r‖≤C*ε*Real.exp (-α*(r:ℝ)) := by
    have mem := mem_range.mp hr
    have rn : r≤n := by omega
    let l : Fin (n+1) := ⟨r,Nat.lt_succ_of_le rn⟩
    have d : endDepth l=r := min_eq_left (by change r≤n-r; omega)
    have e0 := loc n M ε hε he (l,0)
    dsimp only [endWeight,Prod.fst] at e0; rw [d] at e0
    simpa only [V,openLayerContrast,layerContrast,dif_pos rn,Complex.norm_real,Real.norm_eq_abs] using e0
  calc
    _ ≤ ∑ r ∈ range (n/5+1),(1+(r:ℝ))*(C*ε*Real.exp (-α*(r:ℝ))) :=
      sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (b r hr) (by positivity))
    _ = (C*ε)*∑ r ∈ range (n/5+1),(1+(r:ℝ))*Real.exp (-α*(r:ℝ)) := by rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
    _ ≤ (C*ε)*J := mul_le_mul_of_nonneg_left (exponential_first_moment_prefix ha _) (mul_nonneg hC hε)
    _ ≤ _ := by linarith only [hε,show (1+C*J)*ε=ε+C*ε*J by ring]

theorem physical_background_interval {ν ε e : ℝ} {n M : ℕ} [NeZero M] (hν : 0<ν) (hε : 0≤ε)
    (he : ε≤e) (hs : 3*ε<ν^4) (k : Face M) :
    let d := normalBackground ν ε (periodicHartreeValue hν hg hε n M hs) k
    ν^2≤d ∧ d≤ν^2+3*e*(1/ν^2)+8 := by
  intro d
  obtain ⟨cp,cb,_,_⟩ := physical_periodic_hartree_value hν hg hε n M hs
  have lower := mul_nonneg hε cp.le
  have upper := mul_le_mul he cb cp.le (hε.trans he)
  dsimp only [d,normalBackground]
  constructor
  · linarith only [lower,Real.cos_le_one (transverseFrequency k.1),Real.cos_le_one (transverseFrequency k.2)]
  · linarith only [upper,Real.neg_one_le_cos (transverseFrequency k.1),Real.neg_one_le_cos (transverseFrequency k.2)]

end
end SlabHeat3D
