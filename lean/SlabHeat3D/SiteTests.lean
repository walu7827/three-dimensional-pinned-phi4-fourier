import SlabHeat3D.StaticScore
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth

def siteRadius (i : I) (x : Ph) := max 1 (max |x.1 i| |x.2 i|)
def siteSpeed (i : I) (v : Ph) := |v.1 i|+|v.2 i|

omit [NeZero M] in
theorem site_radius_one (i : I) (x : Ph) : 1≤siteRadius i x := le_max_left _ _
omit [NeZero M] in
theorem site_speed_nonneg (i : I) (v : Ph) : 0≤siteSpeed i v := by unfold siteSpeed; positivity

/-- Pointwise bounds used for the local polynomials and their first
derivatives in R21 §2. The speed factor keeps the support of each label. -/
structure SiteTest (i : I) (D : ℝ) (f : Ph → ℝ) : Prop where
  growth : TG f
  value : ∀ x,|f x|≤D*siteRadius i x^4
  direction : ∀ x v,|fderiv ℝ f x v|≤D*siteRadius i x^4*siteSpeed i v

theorem SiteTest.enlarge {i : I} {D E : ℝ} {f : Ph → ℝ}
    (hf : SiteTest i D f) (h : D≤E) : SiteTest i E f :=
  ⟨hf.growth,fun x => (hf.value x).trans (mul_le_mul_of_nonneg_right h (by positivity)),
    fun x v => (hf.direction x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (by positivity)) (site_speed_nonneg i v))⟩

theorem site_test_sum {β : Type*} (s : Finset β) {i : I} {D : β → ℝ}
    {F : β → Ph → ℝ} (hf : ∀ b ∈ s,SiteTest i (D b) (F b)) :
    SiteTest i (∑ b ∈ s,D b) (fun x => ∑ b ∈ s,F b x) := by
  refine ⟨Function.HasTemperateGrowth.sum (fun b hb => (hf b hb).growth),?_,?_⟩
  · intro x
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => (hf b hb).value x)
  · intro x v
    rw [fderiv_fun_sum (fun b hb => (hf b hb).growth.1.differentiable (by simp) x),
      ContinuousLinearMap.sum_apply,Finset.sum_mul,Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b hb => (hf b hb).direction x v)

private theorem power_direction_le {R V : ℝ} (hR : 1≤R)
    {a b : ℝ} (ha : |a|≤R) (hb : |b|≤V) (k : ℕ) :
    |(k:ℝ)*a^(k-1)*b|≤k*R^k*V := by
  rw [abs_mul,abs_mul,Nat.abs_cast,abs_pow]
  have hr := zero_le_one.trans hR
  have h := (pow_le_pow_left₀ (abs_nonneg a) ha (k-1)).trans
    (pow_le_pow_right₀ hR (Nat.sub_le k 1))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) hb (abs_nonneg _) (by positivity)

theorem site_monomial_test (i : I) (a b : ℕ) (hd : a+b≤4) (u : ℝ) :
    SiteTest i (4*|u|) (fun x => u*(x.1 i^a*x.2 i^b)) := by
  refine ⟨(Function.HasTemperateGrowth.const u).mul
    (((phase_position_temperate i).pow a).mul ((phase_momentum_temperate i).pow b)),?_,?_⟩
  · intro x
    have h := site_radius_one i x
    have ha : |x.1 i|≤siteRadius i x := le_max_of_le_right (le_max_left _ _)
    have hb : |x.2 i|≤siteRadius i x := le_max_of_le_right (le_max_right _ _)
    rw [abs_mul,abs_mul,abs_pow,abs_pow]
    have r := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha a)
      (pow_le_pow_left₀ (abs_nonneg _) hb b) (by positivity) (pow_nonneg (zero_le_one.trans h) _)
    rw [←pow_add] at r
    exact mul_le_mul (by linarith [abs_nonneg u]) (r.trans (pow_le_pow_right₀ h hd))
      (by positivity) (by positivity)
  · intro x v
    let Q : Ph →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    let P : Ph →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
    have e : fderiv ℝ (fun y : Ph => u*(y.1 i^a*y.2 i^b)) x v =
        u*((a*x.1 i^(a-1)*v.1 i)*x.2 i^b+x.1 i^a*(b*x.2 i^(b-1)*v.2 i)) := by
      change fderiv ℝ (fun y => u*(Q y^a*P y^b)) x v=_
      have t := (((Q.hasFDerivAt (x:=x) |>.pow a).mul (P.hasFDerivAt.pow b)).const_mul u).fderiv
      simp only [Pi.mul_apply] at t
      rw [t]
      simp [Q,P,smul_eq_mul]
      ring
    let R := siteRadius i x
    let V := siteSpeed i v
    have hR : 1≤R := site_radius_one i x
    have hr := zero_le_one.trans hR
    have hv : 0≤V := site_speed_nonneg i v
    have ha : |x.1 i|≤R := le_max_of_le_right (le_max_left _ _)
    have hb : |x.2 i|≤R := le_max_of_le_right (le_max_right _ _)
    have aa := power_direction_le hR ha
      (show |v.1 i|≤V from le_add_of_nonneg_right (abs_nonneg _)) a
    have bb := power_direction_le hR hb
      (show |v.2 i|≤V from le_add_of_nonneg_left (abs_nonneg _)) b
    rw [e,abs_mul]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg u)).trans
    rw [abs_mul,abs_mul (x.1 i^a),abs_pow,abs_pow]
    have t := add_le_add
      (mul_le_mul aa (pow_le_pow_left₀ (abs_nonneg _) hb b) (by positivity) (by positivity))
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha a) bb (abs_nonneg _) (by positivity))
    apply (mul_le_mul_of_nonneg_left t (abs_nonneg u)).trans
    have d : (a:ℝ)+b≤4 := by exact_mod_cast hd
    have l := mul_le_mul d (pow_le_pow_right₀ hR hd) (by positivity) (by norm_num)
    rw [pow_add] at l
    change _≤4*|u| * R^4*V
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (abs_nonneg u)) hv]


end
end SlabHeat3D
