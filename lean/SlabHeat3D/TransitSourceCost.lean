import SlabHeat3D.TransitSource

namespace SlabHeat3D
open MeasureTheory
open scoped ContDiff BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε

theorem physical_transit_gradient_form {f : Phase n M → ℝ} (htf : Function.HasTemperateGrowth f) :
    (∫ x,f x*(-(n:ℝ)*generator ν g ε 0 f x) ∂G)=
      ∫ x,∑ i : BathPort M,(transitFaceGradient i f x)^2 ∂G := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let q := fun (i : Site n M) (x : Phase n M) => (momentumD i f x)^2
  have hi (i) : Integrable (q i) G :=
    (physical_temperate_integrable hν hg hε ((phase_direction_temperate htf (momentumDirection i)).pow 2)).1
  have e (x : Phase n M) : (∑ i : BathPort M,(transitFaceGradient i f x)^2)=
      (n:ℝ)*((∑ a : Face M,q (left a) x)+∑ a : Face M,q (right a) x) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [transitFaceGradient,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),heatSite,if_true,Bool.false_eq_true,if_false,←Finset.mul_sum,q]; ring
  simp_rw [e]; rw [integral_const_mul,integral_add (integrable_finset_sum _ fun i _ => hi (left i)) (integrable_finset_sum _ fun i _ => hi (right i)),
    integral_finset_sum _ fun i _ => hi (left i),integral_finset_sum _ fun i _ => hi (right i)]
  exact physical_transit_dirichlet_form hν hg hε htf

/-- Squared dual dissipation estimate with its exact dimension-independent
factor, for the signed heat source of the actual Gibbs slab. It applies directly to unbounded polynomial trial functions. -/
theorem physical_transit_source_cost {f : Phase n M → ℝ} (htf : Function.HasTemperateGrowth f) :
    2*(∫ x,transitSource x*f x ∂G)^2 ≤ ∫ x,f x*(-(n:ℝ)*generator ν g ε 0 f x) ∂G := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  let H := fun i => transitFaceWeight (n:=n) (M:=M) i
  let X := fun i => transitFaceGradient (n:=n) (M:=M) i f
  let B := ∫ x,∑ i,H i x*X i x ∂G
  let hh := fun x : Phase n M => ∑ i,H i x^2
  let hx := fun x : Phase n M => ∑ i,H i x*X i x
  let xx := fun x : Phase n M => ∑ i,X i x^2
  have mH (i) : Function.HasTemperateGrowth (H i) := by
    unfold H transitFaceWeight
    simp only [div_eq_mul_inv]
    exact ((Function.HasTemperateGrowth.const _).mul (phase_momentum_temperate _)).mul (Function.HasTemperateGrowth.const _)
  have mX (i) : Function.HasTemperateGrowth (X i) :=
    (Function.HasTemperateGrowth.const _).mul (phase_direction_temperate htf (momentumDirection _))
  have h0 : (∫ x,hh x ∂G)=1/2 := physical_transit_face_norm hν hg hε
  have ihh : Integrable hh G := Integrable.of_integral_ne_zero (h0.trans_ne (by norm_num))
  have ihx : Integrable hx G := integrable_finset_sum _ fun i _ =>
    (physical_temperate_integrable hν hg hε ((mH i).mul (mX i))).1
  have ixx : Integrable xx G := integrable_finset_sum _ fun i _ =>
    (physical_temperate_integrable hν hg hε ((mX i).pow 2)).1
  have positive (a : ℝ) (x : Phase n M) : 0≤a^2*hh x-2*a*hx x+xx x := by
    have e : a^2*hh x-2*a*hx x+xx x=∑ i,(a*H i x-X i x)^2 := by
      simp only [hh,hx,xx,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hi : 0≤∫ x,(2*B)^2*hh x-2*(2*B)*hx x+xx x ∂G := integral_nonneg (positive (2*B))
  have hab : Integrable (fun x => (2*B)^2*hh x-2*(2*B)*hx x) G :=
    (ihh.const_mul _).sub (ihx.const_mul _)
  rw [integral_add hab ixx,integral_sub (ihh.const_mul _) (ihx.const_mul _),integral_const_mul,integral_const_mul,h0] at hi
  change 0≤(2*B)^2*(1/2)-2*(2*B)*B+∫ x,xx x ∂G at hi
  rw [physical_transit_source_pair hν hg hε htf,physical_transit_gradient_form hν hg hε htf]
  change 2*B^2≤∫ x,xx x ∂G
  linarith only [hi]

end
end SlabHeat3D
