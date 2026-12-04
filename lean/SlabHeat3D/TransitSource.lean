import SlabHeat3D.GibbsGreen
import SlabHeat3D.PhysicalHeatResponse

namespace SlabHeat3D
open MeasureTheory
open scoped NNReal ContDiff BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

def transitSource (x : Phase n M) := Real.sqrt ((n:ℝ)/area M)*sigma x.2
def transitFaceWeight (i : BathPort M) (x : Phase n M) :=
  (if i.1 then (-1:ℝ) else 1)*x.2 (heatSite i)/(2*Real.sqrt (area M))
def transitFaceGradient (i : BathPort M) (f : Phase n M → ℝ) (x : Phase n M) :=
  Real.sqrt (n:ℝ)*momentumD (heatSite i) f x

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε

private theorem weighted_face_derivative (i : Site n M) {f : Phase n M → ℝ}
    (htf : Function.HasTemperateGrowth f) :
    (∫ x,x.2 i*momentumD i f x ∂G)=∫ x,(x.2 i^2-1)*f x ∂G := by
  let L := (ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.snd ℝ (Field n M) (Field n M))
  have h := gibbs_direction_ibp hν hg hε (momentumDirection i) L.hasTemperateGrowth htf
  change (∫ x,L x*momentumD i f x ∂G)=∫ x,(L x*momentumD i (energy ν g ε) x-fderiv ℝ L x (momentumDirection i))*f x ∂G at h
  apply h.trans; apply integral_congr_ae; filter_upwards with x
  rw [momentumD_energy,L.fderiv]; simp [L,momentumDirection,sq]

/-- The normalized boundary vector of the microscopic dissipation proof
has exact squared Gibbs norm one half, summed over both distinct sets of ports. -/
theorem physical_transit_face_norm :
    (∫ x,∑ i : BathPort M,(transitFaceWeight i x)^2 ∂G)=1/2 := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  have hA : 0<area M := by unfold area; have := NeZero.pos M; positivity
  have p (i : BathPort M) (x : Phase n M) :
      transitFaceWeight i x ^ 2=(x.2 (heatSite i))^2/(4*area M) := by
    rcases i with ⟨b,a⟩
    cases b <;> simp [transitFaceWeight,mul_pow,div_pow,Real.sq_sqrt hA.le]
    <;> ring
  have h (i : BathPort M) : (∫ x,(transitFaceWeight i x)^2 ∂G)=1/(4*area M) := by
    simp_rw [p]; rw [integral_div,gibbs_momentum_unit hν hg hε]
  have hi (i : BathPort M) : Integrable (fun x : Phase n M => transitFaceWeight i x ^ 2) G :=
    Integrable.of_integral_ne_zero ((h i).trans_ne (by positivity))
  rw [integral_finset_sum _ fun i _ => hi i]; simp_rw [h]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have card : (Fintype.card (BathPort M):ℝ)=2*area M := by simp [BathPort,area,pow_two]
  rw [card]; field_simp; norm_num

/-- The scaled face source is the weak adjoint of the *actual* face
momentum derivatives at the physical signed reservoir vector. -/
theorem physical_transit_source_pair {f : Phase n M → ℝ} (htf : Function.HasTemperateGrowth f) :
    (∫ x,transitSource x*f x ∂G)=
      ∫ x,∑ i : BathPort M,transitFaceWeight i x*transitFaceGradient i f x ∂G := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let A := fun (i : Site n M) (x : Phase n M) => x.2 i*momentumD i f x
  let B := fun (i : Site n M) (x : Phase n M) => (x.2 i^2-1)*f x
  let c := Real.sqrt ((n:ℝ)/area M)/2
  have hA (i) : Integrable (A i) G :=
    (physical_temperate_integrable hν hg hε ((phase_momentum_temperate i).mul (phase_direction_temperate htf (momentumDirection i)))).1
  have hB (i) : Integrable (B i) G :=
    (physical_temperate_integrable hν hg hε ((((phase_momentum_temperate i).pow 2).sub (Function.HasTemperateGrowth.const 1)).mul htf)).1
  have hD : 0<area M := by unfold area; have := NeZero.pos M; positivity
  have e1 (x : Phase n M) : transitSource x*f x=c*((∑ a : Face M,B (left a) x)-∑ a : Face M,B (right a) x) := by
    unfold transitSource sigma c B
    rw [←Finset.sum_mul,←Finset.sum_mul]; ring
  have e2 (x : Phase n M) : (∑ i : BathPort M,transitFaceWeight i x*transitFaceGradient i f x)=
      c*((∑ a : Face M,A (left a) x)-∑ a : Face M,A (right a) x) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    have leftTerm (a : Face M) : transitFaceWeight (false,a) x*transitFaceGradient (false,a) f x=c*A (left a) x := by
      simp only [transitFaceWeight,transitFaceGradient,heatSite,Bool.false_eq_true,if_false,one_mul,c,A,Real.sqrt_div (Nat.cast_nonneg n)]
      ring
    have rightTerm (a : Face M) : transitFaceWeight (true,a) x*transitFaceGradient (true,a) f x= -(c*A (right a) x) := by
      simp only [transitFaceWeight,transitFaceGradient,heatSite,if_true,neg_one_mul,c,A,Real.sqrt_div (Nat.cast_nonneg n)]
      ring
    simp_rw [leftTerm,rightTerm]; rw [Finset.sum_neg_distrib,←Finset.mul_sum,←Finset.mul_sum]; ring
  have face (k : Face M → Site n M) : (∫ x,∑ a,A (k a) x ∂G)=∫ x,∑ a,B (k a) x ∂G := by
    rw [integral_finset_sum _ fun i _ => hA (k i),integral_finset_sum _ fun i _ => hB (k i)]
    exact Finset.sum_congr rfl fun i _ => weighted_face_derivative hν hg hε (k i) htf
  simp_rw [e1,e2,integral_const_mul]
  rw [integral_sub (integrable_finset_sum _ fun i _ => hA (left i)) (integrable_finset_sum _ fun i _ => hA (right i)),
      integral_sub (integrable_finset_sum _ fun i _ => hB (left i)) (integrable_finset_sum _ fun i _ => hB (right i)),face,face]

end
end SlabHeat3D
