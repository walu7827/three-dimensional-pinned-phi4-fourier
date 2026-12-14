import SlabHeat3D.PotentialWork
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.Trajectory
/-! A deterministic estimate for the true pinning and bond forces acting on a
prescribed momentum shift. This estimate does not differentiate the noise. -/
namespace SlabHeat3D.Bonded
noncomputable section
variable {n M : ℕ}
variable [BondWeights n]

private def WorkBound (V : Field n M → ℝ) (q w : Field n M) : Prop :=
  ∃ a, HasDerivAt (fun t : ℝ => V (q+t • w)) a 0 ∧ a ≤ 4*(V q + V w)

private theorem add_bound {U V : Field n M → ℝ} {q w} (hu : WorkBound U q w)
    (hv : WorkBound V q w) : WorkBound (fun v => U v + V v) q w := by
  obtain ⟨a,ha,ba⟩ := hu
  obtain ⟨b,hb,bb⟩ := hv
  exact ⟨a+b,ha.add hb,by dsimp; linarith⟩

private theorem scale_bound {V : Field n M → ℝ} {q w} {c : ℝ} (hc : 0 ≤ c)
    (hv : WorkBound V q w) : WorkBound (fun v => c*V v) q w := by
  obtain ⟨b,hb,bb⟩ := hv
  exact ⟨c*b,hb.const_mul c,by dsimp; nlinarith [mul_le_mul_of_nonneg_left bb hc]⟩

private theorem sum_bound {ι : Type*} [Fintype ι] (V : ι → Field n M → ℝ) {q w}
    (hv : ∀ i, WorkBound (V i) q w) : WorkBound (fun v => ∑ i, V i v) q w := by
  classical
  choose a ha ba using hv
  refine ⟨∑ i,a i,HasDerivAt.fun_sum (fun i _ => ha i),?_⟩
  simpa only [Finset.mul_sum,Finset.sum_add_distrib,mul_add] using Finset.sum_le_sum (fun i _ => ba i)

private theorem power_bound (f : Field n M → ℝ) (q w) (h : ∀ t : ℝ, f (q + t • w) = f q + t*f w) :
    WorkBound (fun v => f v ^ 2) q w ∧ WorkBound (fun v => f v ^ 4) q w := by
  have hl : HasDerivAt (fun t : ℝ => f (q+t • w)) (f w) 0 := by
    simp_rw [h]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (f w)).const_add (f q))
  constructor
  · refine ⟨_,hl.pow 2,?_⟩
    norm_num [h]
    nlinarith [sq_nonneg (f q - f w),sq_nonneg (f q),sq_nonneg (f w)]
  · refine ⟨_,hl.pow 4,?_⟩
    norm_num [h]
    nlinarith [sq_nonneg ((f q - f w)*(f q + f w)),sq_nonneg ((f q-f w)*f q),
      sq_nonneg (f q^2),sq_nonneg (f w^2)]

variable [NeZero M]

theorem potential_work_le (ν : ℝ) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 ≤ ε) (q w : Field n M) :
    fderiv ℝ (potential ν g ε) q w ≤ 4*(potential ν g ε q + potential ν g ε w) := by
  have site (s : Site n M) := power_bound (fun v => v s) q w (fun _ => rfl)
  have bond (i j : Site n M) : WorkBound (fun v => (v i-v j)^2) q w :=
    (power_bound (fun v => v i-v j) q w (fun t => by
      change (q i+t*w i)-(q j+t*w j) = _; dsimp; ring)).1
  have hv : WorkBound (potential ν g ε) q w := by
    unfold potential
    apply add_bound
    · apply sum_bound
      intro s
      apply add_bound
      · rw [show (fun v : Field n M => ν^2*v s^2/2) = (fun v => (ν^2/2)*v s^2) by funext v; ring]
        exact scale_bound (by positivity) (site s).1
      · rw [show (fun v : Field n M => ε*v s^4/4) = (fun v => (ε/4)*v s^4) by funext v; ring]
        exact scale_bound (by positivity) (site s).2
    · apply scale_bound (by positivity)
      apply add_bound
      · apply sum_bound
        intro j
        apply sum_bound
        intro a
        exact scale_bound (bondW_nonneg j) (bond (j.succ,a) (j.castSucc,a))
      · apply sum_bound
        intro s
        exact add_bound (bond (s.1,shiftY s.2) s) (bond (s.1,shiftZ s.2) s)
  obtain ⟨a,ha,ba⟩ := hv
  have hc : ContDiff ℝ 1 (potential (n:=n) (M:=M) ν g ε) := by unfold potential; fun_prop
  have hl : HasDerivAt (fun t : ℝ => q+t • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add q)
  have hd := ((hc.differentiable (by simp)) (q+(0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he : a = fderiv ℝ (potential ν g ε) q w := by simpa using ha.unique hd
  simpa only [← he] using ba

theorem position_energy_direction (ν g ε : ℝ) (q p w : Field n M) :
    fderiv ℝ (energy ν g ε) (q,p) (w,0) = fderiv ℝ (potential ν g ε) q w := by
  let K := fun r : Field n M => ∑ s, r s^2/2
  have hK : DifferentiableAt ℝ K p := by dsimp [K]; fun_prop
  have hV : DifferentiableAt ℝ (potential ν g ε) q := by unfold potential; fun_prop
  have hq := @hasFDerivAt_fst ℝ _ (Field n M) _ _ (Field n M) _ _ (q,p)
  have hp := @hasFDerivAt_snd ℝ _ (Field n M) _ _ (Field n M) _ _ (q,p)
  have h := (hK.hasFDerivAt.comp (q,p) hp).add (hV.hasFDerivAt.comp (q,p) hq)
  change fderiv ℝ ((K ∘ Prod.snd) + ((potential ν g ε) ∘ Prod.fst)) (q,p) (w,0) = _
  rw [h.fderiv]
  simp

end
end SlabHeat3D.Bonded
