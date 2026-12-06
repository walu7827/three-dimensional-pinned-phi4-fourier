import SlabHeat3D.ReturnSourceBound
import SlabHeat3D.ReturnSchur
import SlabHeat3D.Parts44RMS
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

local notation "G" => gibbs n M ν 1 ε
open ProbabilityTheory

include p a s in
/-- Apply the original summable covariance bound in both indices,
retaining the mean square of the coefficients. -/
theorem diagonal152_power (d : S → ℂ) :
    testPower ν 1 ε (returnFluctuation ν ε d)≤siteRMS44 d^2*returnStaticCost ν := by
  let f := returnCentered (n:=n) (M:=M) ν ε
  let C := fun i j => ((∫ x,f i x*f j x ∂G : ℝ):ℂ)
  have row (i) : (∑ j,‖C i j‖)≤returnStaticCost ν := by
    simpa only [C,Complex.norm_real,Real.norm_eq_abs] using return_square_row p a s i
  have sym (i j) : C i j=C j i := by simp only [C,mul_comm (f i _)]
  have op : PairBound C (returnStaticCost ν) :=
    return_schur (sq_nonneg _) row (fun j => by simp_rw [fun i => sym i j]; exact row j)
  let D := fun i j x => (conj (d i)*d j)*((f i x*f j x:ℝ):ℂ)
  have b (i j) : Integrable (D i j) G :=
    (physical_temperate_integrable p zero_le_one a
      ((return_centered_growth ν ε i).mul (return_centered_growth ν ε j))).1.ofReal.const_mul _
  have eq (x) : ((‖returnFluctuation ν ε d x‖^2:ℝ):ℂ)=∑ i,∑ j,D i j x := by
    rw [Complex.ofReal_pow,←Complex.conj_mul']
    simp only [returnFluctuation,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      unfold D f
      push_cast
      ring
  have vp := slab_volume_pos (n:=n) (M:=M)
  rw [testPower,div_le_iff₀ vp]
  refine le_trans (le_abs_self _) ?_
  rw [←Real.norm_eq_abs,←Complex.norm_real,←integral_complex_ofReal]
  simp_rw [eq]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => b i j))]
  simp_rw [integral_finset_sum _ (fun j _ => b _ j)]
  have e (i j) : (∫ x,D i j x ∂G)=conj (d i)*C i j*d j := by
    unfold D C
    rw [integral_const_mul,integral_complex_ofReal]
    ring
  simp_rw [e]
  refine (op (fun i => conj (d i)) d).trans_eq ?_
  rw [show cLength (fun i => conj (d i))=cLength d by simp [cLength,cMass],
    siteRMS44,mul_pow,inv_pow,Real.sq_sqrt vp.le]
  field_simp

theorem diagonal152_source (hn : 0<n) (d : S → ℂ) {T : ℝ} (ht : 0≤T) (ξ : ℝ) :
    ‖sourceRead ν 1 ε T ξ (fourthWick U (returnSiteMatrix U d))‖≤
      Real.sqrt (T/((n:ℝ)+1))*(siteRMS44 d*Real.sqrt (returnStaticCost ν)) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  let Q := fourthWick U (returnSiteMatrix U d)
  let z := ∑ i,d i*((hartreeProfile n M p zero_le_one a s i-
    (∫ x : Phase n M,x.1 i^2 ∂G):ℝ):ℂ)
  have e : Q-(fun _ => -z)=returnFluctuation ν ε d := by
    funext x
    rw [Pi.sub_apply,sub_neg_eq_add]
    unfold Q fourthWick z returnFluctuation
    rw [return_site_wick p a s,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold returnCentered; push_cast; ring
  have q : MemLp Q 2 G :=
    temperate_complex_mem p zero_le_one a (phase_polys_growth (wick_tensor_mem _ _ _))
  have f : MemLp (returnFluctuation ν ε d) 2 G := e ▸ q.sub (memLp_const _)
  have k := source_read_sub p zero_le_one a hn ξ ht q (memLp_const (-z))
  rw [e,return_source_constant p a hn ht,sub_zero] at k
  change ‖sourceRead ν 1 ε T ξ Q‖≤_
  rw [←k]
  refine (source_read_bound p zero_le_one a hn ξ ht f).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have r : 0≤siteRMS44 d := mul_nonneg (by positivity) (coeff_nonneg _)
  exact (Real.sqrt_le_sqrt (diagonal152_power p a s d)).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq r])

end
end SlabHeat3D.EulerSum
