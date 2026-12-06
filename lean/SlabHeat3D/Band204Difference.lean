import SlabHeat3D.Local203Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

open Matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lip204 {f g : ℝ → E} (d : ∀ t,HasDerivAt f (g t) t) {C : ℝ}
    (b : ∀ t ∈ Icc (0:ℝ) 1,‖g t‖≤C) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (h : t≤u) :
    ‖f u-f t‖≤C*(u-t) := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] using
    (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (d v).hasDerivWithinAt) b ht hu

private theorem step204 {f g l : ℝ → E} (d : ∀ t,HasDerivAt f (g t) t)
    (e : ∀ t,HasDerivAt g (l t) t) {C : ℝ} (cp : 0≤C)
    (b : ∀ t ∈ Icc (0:ℝ) 1,‖l t‖≤C) {t h : ℝ}
    (tp : 0≤t) (hp : 0<h) (u : t+h≤1) :
    h*‖g t‖≤‖f (t+h)‖+‖f t‖+C*h*h := by
  let F := fun r : ℝ => f r-r • g t
  have a (r : ℝ) : HasDerivAt F (g r-g t) r := by
    simpa using (d r).sub ((hasDerivAt_id' r).smul_const (g t))
  have q : ‖F (t+h)-F t‖≤C*h*h := by
    have w := (convex_Icc t (t+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (a v).hasDerivWithinAt) (C:=C*h) (by
        intro r hr
        exact (lip204 e b ⟨tp,by linarith⟩ ⟨tp.trans hr.1,hr.2.trans u⟩ hr.1).trans
          (mul_le_mul_of_nonneg_left (by linarith [hr.2]) cp))
      ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩
    simpa [abs_of_pos hp] using w
  rw [←abs_of_pos hp,←Real.norm_eq_abs,←norm_smul]
  rw [Real.norm_eq_abs,abs_of_pos hp]
  have r := norm_sub_le (f (t+h)-f t) (F (t+h)-F t)
  rw [show f (t+h)-f t-(F (t+h)-F t)=h • g t by unfold F; rw [add_smul]; abel] at r
  exact r.trans (add_le_add (norm_sub_le ..) q)

private theorem radius204 {R δ C : ℝ} (r : 0<R) (d : 0<δ) (c : 0≤C) :
    ∃ h : ℝ, 0<h ∧ h≤R ∧ C*h≤δ/2 := by
  let h := min R (δ/2/(C+1))
  have e : 0<h := lt_min r (by positivity)
  refine ⟨h,e,min_le_left ..,?_⟩
  have u := (le_div_iff₀ (by linarith : 0<C+1)).mp
    (show h≤δ/2/(C+1) from min_le_right ..)
  linarith

/-- R23 (204). Use the same small integral threshold in every Hilbert
space, including when the dimension of the unmarked slots varies. -/
theorem jets204 (C : ℕ → ℝ) (cp : ∀ j,0≤C j) (r : ℕ) {δ : ℝ} (hd : 0<δ) :
    ∃ μ : ℝ, 0<μ ∧ ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : ℕ → ℝ → F), (∀ j t, HasDerivAt (f j) (f (j+1) t) t) →
      (∀ j t, t ∈ Icc (0:ℝ) 1 → ‖f j t‖≤C j) →
      (∫ t in (0:ℝ)..1,‖f 0 t‖^2)<μ →
      ∀ t ∈ Icc (0:ℝ) ((1/2:ℝ)^(r+1)), ‖f r t‖<δ := by
  induction r generalizing δ with
  | zero =>
    obtain ⟨h,hp,hs,hc⟩ := radius204 (by norm_num : (0:ℝ)<1/2) hd (cp 1)
    refine ⟨h*(δ/2)^2,by positivity,?_⟩
    intro F _ _ f d b e t ht
    norm_num at ht
    by_contra! g
    have u : t+h≤1 := by linarith [ht.2]
    have c : Continuous (fun v => ‖f 0 v‖^2) :=
      (continuous_iff_continuousAt.mpr fun v => (d 0 v).continuousAt).norm.pow 2
    have w := intervalIntegral.integral_mono_on (μ:=volume)
      (show t≤t+h by linarith) (intervalIntegrable_const (a:=t) (b:=t+h) (c:=(δ/2)^2))
      (c.intervalIntegrable _ _) (by
        intro v hv
        have q := lip204 (d 0) (b 1) ⟨ht.1,by linarith⟩ ⟨ht.1.trans hv.1,hv.2.trans u⟩ hv.1
        have z := mul_le_mul_of_nonneg_left (show v-t≤h by linarith [hv.2]) (cp 1)
        exact pow_le_pow_left₀ (by positivity) (by linarith [(abs_le.mp (abs_norm_sub_norm_le (f 0 v) (f 0 t))).1]) 2)
    rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at w
    exact (not_le_of_gt e) (w.trans (intervalIntegral.integral_mono_interval ht.1
      (by linarith) u (Eventually.of_forall fun _ => sq_nonneg _) (c.intervalIntegrable _ _)))
  | succ r ih =>
    obtain ⟨h,hp,hs,hc⟩ := radius204 (by positivity : (0:ℝ)<(1/2:ℝ)^(r+2)) hd (cp (r+2))
    obtain ⟨μ,mp,q⟩ := ih (δ:=h*δ/4) (by positivity)
    refine ⟨μ,mp,?_⟩
    intro F _ _ f d b e t ht
    have v := q F f d b e
    have l : (1/2:ℝ)^(r+1)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have u : t+h≤(1/2:ℝ)^(r+1) := by
      have j : t≤(1/2:ℝ)^(r+2) := ht.2
      rw [pow_succ] at j hs
      linarith
    have w := step204 (d r) (d (r+1)) (cp (r+2)) (b (r+2)) ht.1 hp (u.trans l)
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [v t ⟨ht.1,by linarith⟩,v (t+h) ⟨add_nonneg ht.1 hp.le,u⟩,
      mul_le_mul_of_nonneg_right hc hp.le]

end
end SlabHeat3D.EulerSum
