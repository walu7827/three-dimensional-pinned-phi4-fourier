import SlabHeat3D.Old218Mixed
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- One new and one old mark in (216), before the ε multiplier.
All choices after n may vary with the board. -/
theorem mixed_limit218 {ν : ℝ} (p : 0<ν) (P Q : RealPoly211) (k : ℕ)
    {b C Z L X Y η : ℝ} (bp : 0≤b) (hc : 0<C) (zp : 0≤Z)
    (xp : 0≤X) (yp : 0≤Y) (hp : 0<η) :
    ∀ᶠ n : ℕ in atTop,∀ M : ℕ,∀ [NeZero M],∀ {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
      let W := hartreeEnergyRoot n M p zero_le_one a s
      let F := board211 P Q (energyDriftMatrix W)ᵀ
      let A := drift214 W ε P Q
      ∀ R : ℝ,ε^2*R≤b → ‖F‖≤L →
      (∀ t ∈ Icc (0:ℝ) R,positionMaximum W W⁻¹ t≤C*(1+t)^(-((7:ℝ)/6))) →
      (∀ t ∈ Icc (0:ℝ) R,outer215 W (NormedSpace.exp ((ε^2*t) • F)) 0 0 Z) →
      ∀ w : ℝ → ℝ,Continuous w → (∀ t ∈ Icc (0:ℝ) R,|w t|≤1) →
      ∀ x : ℝ → ComplexSlots (SlabCoord (Site n M)) (k+1),Continuous x →
      (∀ t ∈ Icc (0:ℝ) R,layerSize (x t)≤X) →
      (∀ t ∈ Icc (0:ℝ) R,reads215 W 0 (x t) Y) →
      ∀ e : MarkLayout (k+3) (k+1),mixed192 e → ∀ σ c,
        size193 σ W 0 e c (∫ t in Icc (0:ℝ) R,w t •
          tensor214 (NormedSpace.exp (t • A)) (rawRise W⁻¹ (x t)))≤η := by
  classical
  choose! K kp red using fun (t δ : ℝ) (ht : 0≤t) (hd : 0<δ) => reduce192 p ht hd
  let G := Real.exp (b*L)^(k+1)*Z
  have gp : 0≤G := by unfold G; positivity
  have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
  have lim := uniform_cut218 (A:=G*(freshCost ν 1 C*X)) (D:=G*X)
    (by positivity) (mul_nonneg gp xp) (fun t δ => G*(|K t δ| *Y)) (fun _ _ => by positivity) hp
  filter_upwards [lim,eventually_gt_atTop 0] with n cut hn
  intro M inst ε a s W F A R scale op decay outer w cw unit x cx size read e mix σ c
  have sn : 0<Real.sqrt n := by positivity
  let y := fun t => tensor214 (NormedSpace.exp (t • A)) (rawRise W⁻¹ (x t))
  have cy := tensor_cont215 A (raw_cont215 W⁻¹ cx)
  let f := fun t => size193 σ W 0 e c (y t)
  have cf : Continuous f := size_curve218 W e σ c cy
  refine (read_lone215 W 0 σ c e cy cw
    (show Integrable f (volume.restrict (Icc (0:ℝ) R)) from
      cf.continuousOn.integrableOn_compact isCompact_Icc)
    (fun t ht => mul_le_of_le_one_left (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _))
      (unit t ht))).trans (cut R f cf ?_)
  intro t ht
  have ts := (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ε)).trans scale
  refine ⟨div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _),?_,?_⟩
  · have hit : touchesNew e := ⟨mix.choose,mix.choose_spec.1⟩
    have q := fresh_point215 p a s P Q ht.1 le_rfl hc zp ts
      (fun r hr => decay r ⟨hr.1,by linarith [hr.2,ht.2]⟩) (outer t ht) e hit (x t) (size t ht) σ c
    rw [add_zero] at q
    have mp := mark_decay_pos ht.1
    refine q.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left op bp)) (k+1))
      (by positivity : 0≤Z*(markDecay t*(freshCost ν 1 C*X)))).trans_eq ?_)
    unfold G
    ac_rfl
  · intro δ hd
    have bnd (τ d) := red t δ ht.1 hd n M a s e mix τ d (x t) (Y/Real.sqrt n)
      (div_nonneg yp sn.le) (fun _ u v b => (le_div_iff₀' sn).mpr (read t ht u v b))
    have q := mixed_point218 p a s P Q ht.1 bp zp op ts (outer t ht) e (x t)
      (H:=|K t δ| *(Y/Real.sqrt n)+δ*X) (by positivity)
      (fun τ d => (bnd τ d).trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
        (mul_le_mul_of_nonneg_left (size t ht) hd.le))) σ c
    exact q.trans_eq (by unfold G; ring)

end
end SlabHeat3D.EulerSum
