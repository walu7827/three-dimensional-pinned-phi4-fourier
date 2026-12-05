import SlabHeat3D.ResponseFormGap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {ν ℓ : ℝ}
variable {n M : ℕ} [NeZero M]
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
local notation "N" => Fin (n+1)
variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4) (hn : 0<n)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s

local notation "μ" => cellLaw.prod waveLaw
local notation "D" => InnerProductSpace.toDual ℂ (Lp ℂ 2 (cellLaw.prod waveLaw))

/-- R12 (106), on the full symbol space before restricting the tests
in R13. The conjugation converts the Riesz vector to the paper's
bilinear convention. Negative times are extended by the value at zero. -/
def responseVector (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1) (b : ℝ) : H :=
  star ((D).symm (responseDual (M:=M) p he s hn hl hu (le_max_right b 0)))

private theorem vector_at (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1) {b : ℝ} (hb : 0≤b) :
    responseVector (M:=M) p he s hn hl hu b=star ((D).symm (responseDual (M:=M) p he s hn hl hu hb)) := by
  unfold responseVector
  have h (t : ℝ) (ht : 0≤t) (eq : t=b) :
      star ((D).symm (responseDual (M:=M) p he s hn hl hu ht))=
        star ((D).symm (responseDual (M:=M) p he s hn hl hu hb)) := by subst t; rfl
  exact h _ _ (max_eq_left hb)

theorem response_vector_pair (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1)
    {b : ℝ} (hb : 0≤b) (f : H) :
    (∫ x,f x*responseVector (M:=M) p he s hn hl hu b x ∂μ)=
      responseAtTest ν e ℓ (fourthWick W (responseMatrix u f)) b := by
  let y := (D).symm (responseDual (M:=M) p he s hn hl hu hb)
  have h : ⟪y,f⟫_ℂ=responseAtTest ν e ℓ (fourthWick W (responseMatrix u f)) b :=
    InnerProductSpace.toDual_symm_apply
  rw [vector_at p he s hn hl hu hb,←h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star y] with x a
  rw [RCLike.inner_apply]
  exact congrArg (f x * ·) a

private theorem star_distance (a b : H) : dist (star a) (star b)=dist a b := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,Lp.norm_def,Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
  filter_upwards [Lp.coeFn_sub (star a) (star b),Lp.coeFn_sub a b,Lp.coeFn_star a,Lp.coeFn_star b]
    with x i j k l
  rw [i,j,Pi.sub_apply,Pi.sub_apply,k,l,Pi.star_apply,Pi.star_apply,←star_sub,norm_star]

theorem response_vector_zero (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1) :
    responseVector (M:=M) p he s hn hl hu 0=0 := by
  have z : responseDual (M:=M) p he s hn hl hu (le_refl 0)=0 :=
    ContinuousLinearMap.ext (response_form_zero p he s hn hl u)
  rw [vector_at p he s hn hl hu le_rfl,z,map_zero]
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (0 : H),Lp.coeFn_zero ℂ 2 μ] with x a b
  rw [a,Pi.star_apply,b,Pi.zero_apply,star_zero]

/-- The dimension-independent time modulus in (107). -/
theorem response_vector_gap (hl : 0<ℓ) {u : N → ℂ} (hu : cMass u=1)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ‖responseVector (M:=M) p he s hn hl hu b-responseVector (M:=M) p he s hn hl hu a‖≤
      responseCost ν ℓ*Real.sqrt |b-a| := by
  rw [vector_at p he s hn hl hu hb,vector_at p he s hn hl hu ha,←dist_eq_norm_sub,
    star_distance,(D).symm.dist_map,dist_eq_norm_sub]
  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (response_cost_nonneg _ _) (Real.sqrt_nonneg _))
    (response_form_gap p he s hn hl hu ha hb)

end
end SlabHeat3D
