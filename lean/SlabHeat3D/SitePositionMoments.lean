import SlabHeat3D.SummedPositionMoments
import Mathlib.Analysis.Convex.Deriv

namespace SlabHeat3D
open Set MeasureTheory
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private def bondMoment (i a b : Site n M) (f : Field n M) : ℝ :=
  (if b=i then f b-f a else 0)+(if a=i then f a-f b else 0)
private def lapMoment (i : Site n M) (f : Field n M) :=
  (∑ k : Fin n,∑ b : Face M,bondMoment i (k.castSucc,b) (k.succ,b) f)+
  ∑ j : Site n M,(bondMoment i j (j.1,shiftY j.2) f+bondMoment i j (j.1,shiftZ j.2) f)

omit [NeZero M] in
private theorem tangent_power (k : ℕ) (a b : ℝ) :
    a^(2*k+2)-b^(2*k+2)≤((2*k+2:ℕ):ℝ)*a^(2*k+1)*(a-b) := by
  let r := 2*k+2
  have hr : Even r := ⟨k+1,by dsimp only [r]; omega⟩
  have hc : ConvexOn ℝ univ (fun y : ℝ => y^r) := hr.convexOn_pow
  have hd : HasDerivAt (fun y : ℝ => y^r) ((r:ℝ)*a^(2*k+1)) a := by
    simpa only [show r-1=2*k+1 by rfl,mul_one] using (hasDerivAt_id a).pow r
  change a^r-b^r≤(r*a^(2*k+1))*(a-b)
  rcases lt_trichotomy a b with hab|hab|hab
  · have h := hc.le_slope_of_hasDerivAt (mem_univ a) (mem_univ b) hab hd
    rw [slope_def_field] at h; have e := (le_div_iff₀ (sub_pos.mpr hab)).mp h; linarith only [e]
  · simp [hab]
  · have h := hc.slope_le_of_hasDerivAt (mem_univ b) (mem_univ a) hab hd
    rw [slope_def_field] at h; exact (div_le_iff₀ (sub_pos.mpr hab)).mp h

/-- A discrete maximum-principle comparison for each individual pin force.
All incident bonds, including periodic loops, are retained. -/
private theorem site_force_bound (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε)
    (i : Site n M) (k : ℕ) (x : Phase n M) :
    ν^2*x.1 i^(2*k+2)+g/((2*k+2:ℕ):ℝ)*lapMoment i (fun j => x.1 j^(2*k+2))≤
      x.1 i^(2*k+1)*positionD i (energy ν g ε) x := by
  let r := 2*k+2
  let m := 2*k+1
  let X := x.1
  let U := fun j => X j^r
  let w : Field n M := X i^m • (Pi.single i 1 : Field n M)
  have hr : 0<(r:ℝ) := by dsimp [r]; positivity
  have wd (j) : w j=if j=i then X i^m else 0 := by simp [w,Pi.single_apply,eq_comm,mul_ite]
  have e := potential_direction_explicit ν g ε X w
  have lhs : fderiv ℝ (potential ν g ε) X w=X i^m*positionD i (energy ν g ε) x := by
    dsimp only [w]; rw [map_smul,smul_eq_mul,show positionD i (energy ν g ε) x=fderiv ℝ (potential ν g ε) X (Pi.single i 1) from position_energy_direction ν g ε X x.2 _]
  have edge (a b : Site n M) : bondMoment i a b U/(r:ℝ)≤(X b-X a)*(w b-w a) := by
    by_cases ha : a=i <;> by_cases hb : b=i
    · simp [ha,hb,bondMoment]
    · subst a
      simp only [bondMoment,hb,if_false,if_true,zero_add,wd,zero_sub]
      apply (div_le_iff₀ hr).mpr
      have h := tangent_power k (X i) (X b)
      change U i-U b≤(r:ℝ)*X i^m*(X i-X b) at h
      linarith only [h]
    · subst b
      simp only [bondMoment,ha,if_false,if_true,add_zero,wd,sub_zero]
      apply (div_le_iff₀ hr).mpr
      have h := tangent_power k (X i) (X a)
      change U i-U a≤(r:ℝ)*X i^m*(X i-X a) at h
      linarith only [h]
    · simp [bondMoment,ha,hb,wd]
  have hn := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin n) _ => Finset.sum_le_sum (s:=Finset.univ) (fun (b : Face M) _ => edge (j.castSucc,b) (j.succ,b)))
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Site n M) _ => add_le_add (edge j (j.1,shiftY j.2)) (edge j (j.1,shiftZ j.2)))
  simp only [←add_div,←Finset.sum_div] at hn ht
  have ePin : (∑ j, (ν^2*X j*w j+ε*X j^3*w j))=ν^2*X i^r+ε*X i^(2*(k+2)) := by
    simp only [wd,mul_ite,mul_zero,←ite_add_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [show r=m+1 by rfl,pow_succ,show 2*(k+2)=3+m by dsimp [m]; omega,pow_add]; ring
  rw [lhs,ePin] at e
  change ν^2*X i^r+g/(r:ℝ)*lapMoment i U≤X i^m*positionD i (energy ν g ε) x
  rw [e]; apply add_le_add (le_add_of_nonneg_right (mul_nonneg hε (by rw [Nat.mul_comm 2 _,pow_mul]; exact sq_nonneg _))) _
  have h := add_le_add hn ht; rw [←add_div] at h
  change g/(r:ℝ)*lapMoment i U≤g*_; rw [div_mul_eq_mul_div,mul_div_assoc]; exact mul_le_mul_of_nonneg_left h hg

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "H" => energy (n:=n) (M:=M) ν g ε
local notation "G" => gibbs n M ν g ε
include hν hg hε

/-- Uniform Gaussian even-moment bound at each actual site, including both
free faces and arbitrary transverse sizes. No Poincaré estimate is used. -/
theorem gibbs_site_even_moment (k : ℕ) (i : Site n M) :
    (ν^2)^k*(∫ x : Phase n M,x.1 i^(2*k) ∂G)≤∏ j ∈ Finset.range k,((2*j:ℕ)+1:ℝ) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    let r := 2*k+2
    let m := 2*k+1
    let U := fun (x : Phase n M) (j : Site n M) => x.1 j^r
    let u := fun j => ∫ x,U x j ∂G
    obtain ⟨s,_,hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Site n M)) u Finset.univ_nonempty
    have hmax (j) : u j≤u s := hs j (Finset.mem_univ j)
    have hi (j) : Integrable (fun x => U x j) G := (gibbs_position_power_ibp hν hg hε j r).1
    have hb (a b) : Integrable (fun x => bondMoment s a b (U x)) G ∧ 0≤∫ x,bondMoment s a b (U x) ∂G := by
      by_cases ha : a=s <;> by_cases hc : b=s
      · simp [ha,hc,bondMoment]
      · subst a; simp only [bondMoment,hc,if_true,if_false,zero_add]; exact ⟨(hi s).sub (hi b),by rw [integral_sub (hi s) (hi b)]; exact sub_nonneg.mpr (hmax b)⟩
      · subst b; simp only [bondMoment,ha,if_true,if_false,add_zero]; exact ⟨(hi s).sub (hi a),by rw [integral_sub (hi s) (hi a)]; exact sub_nonneg.mpr (hmax a)⟩
      · simp [ha,hc,bondMoment]
    let N := fun (j : Fin n) (x : Phase n M) => ∑ b : Face M,bondMoment s (j.castSucc,b) (j.succ,b) (U x)
    let B := fun (j : Site n M) (x : Phase n M) => bondMoment s j (j.1,shiftY j.2) (U x)+bondMoment s j (j.1,shiftZ j.2) (U x)
    have hN (j) : Integrable (N j) G := integrable_finset_sum _ fun b _ => (hb (j.castSucc,b) (j.succ,b)).1
    have hB (j) : Integrable (B j) G := (hb j (j.1,shiftY j.2)).1.add (hb j (j.1,shiftZ j.2)).1
    have hL : Integrable (fun x => lapMoment s (U x)) G := (integrable_finset_sum _ (fun j _ => hN j)).add (integrable_finset_sum _ (fun j _ => hB j))
    have hL0 : 0≤∫ x,lapMoment s (U x) ∂G := by
      change 0≤∫ x,(∑ j,N j x)+(∑ j,B j x) ∂G
      rw [integral_add (integrable_finset_sum _ (fun j _ => hN j)) (integrable_finset_sum _ (fun j _ => hB j)),
        integral_finset_sum _ (fun j _ => hN j),integral_finset_sum _ (fun j _ => hB j)]
      apply add_nonneg (Finset.sum_nonneg (fun j _ => ?_)) (Finset.sum_nonneg (fun j _ => ?_))
      · dsimp only [N]; rw [integral_finset_sum _ (fun b _ => (hb (j.castSucc,b) (j.succ,b)).1)]
        exact Finset.sum_nonneg fun b _ => (hb _ _).2
      · dsimp only [B]; rw [integral_add (hb j (j.1,shiftY j.2)).1 (hb j (j.1,shiftZ j.2)).1]; exact add_nonneg (hb _ _).2 (hb _ _).2
    have hk := gibbs_position_power_ibp hν hg hε s (2*k)
    have hr : 0<(r:ℝ) := by dsimp [r]; positivity
    have hI : Integrable (fun x => ν^2*U x s+g/(r:ℝ)*lapMoment s (U x)) G := ((hi s).const_mul _).add (hL.const_mul _)
    have h := integral_mono hI hk.2.1 (fun x => site_force_bound ν hg hε s k x)
    rw [integral_add ((hi s).const_mul _) (hL.const_mul _),integral_const_mul,integral_const_mul,hk.2.2] at h
    have bound : ν^2*u s≤((2*k:ℕ)+1:ℝ)*∫ x : Phase n M,x.1 s^(2*k) ∂G := by
      apply le_trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hg hr.le) hL0)) h
    have hstep := (mul_le_mul_of_nonneg_left (hmax i) (sq_nonneg ν)).trans bound
    have h1 := mul_le_mul_of_nonneg_left hstep (pow_nonneg (sq_nonneg ν) k)
    have h2 := mul_le_mul_of_nonneg_left (ih s) (show 0≤((2*k:ℕ)+1:ℝ) by positivity)
    rw [pow_succ,Finset.prod_range_succ,show 2*(k+1)=r by dsimp [r]; omega]
    change ((ν^2)^k*ν^2)*u i≤_
    linarith only [h1,h2]

end
end SlabHeat3D
