import SlabHeat3D.QuadraticWindowCost
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

/-- R5 (42) on the original R1 double insertion. The constant is chosen
before the slab sequence and before the width and short-time cutoff. -/
theorem reference_approximation {ν δ b A ℓ R : ℝ} (p : 0<ν) (hd : 0<δ)
    (hb : δ≤b) (ha : 0≤A) (hl : 0<ℓ) :
    ∃ C : ℝ,0<C ∧
    ∀ (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n),
      Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ) →
      (∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n) →
      ∀ᶠ n : ℕ in atTop,∃ hs : 3*ε n<ν^4,∀ α T : ℝ,0<α → α≤R → 1≤T → T≤δ*n →
        let z := α*ε n^2
        let W := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
        let c := hartreeProfile n (m n) p oneSpring (he n) hs
        ‖((ε n:ℂ)^2)*middleReading z (δ*n) (b*n) (referenceSimplex W c)-
          ((ε n^2*((n:ℝ)+1):ℝ):ℂ)*recordAverage z (δ*n) (b*n) (periodicInner ν W T)‖≤
          C*(1/(n:ℝ)+(T^(-(1/6):ℝ)+(T+T^2)*(ε n+Real.sqrt (1/((n:ℝ)+1)))+
            T/n*Real.log (2+n))) := by
  obtain ⟨C,hC,h⟩ := reference_window_error p hd hb ha hl
  let D := 2*quadraticCost ν*b*R^2*(ℓ+1)^3
  refine ⟨max D C,lt_of_lt_of_le hC (le_max_right _ _),?_⟩
  intro ε m inst he scale aspect
  filter_upwards [h ε m he scale aspect,eventually_gt_atTop (0:ℕ),
    scale.eventually_const_lt hl,scale.eventually_le_const (show ℓ<ℓ+1 by linarith)]
    with n hn hn' lo hi
  obtain ⟨hs,g⟩ := hn
  refine ⟨hs,?_⟩
  intro α T hα hR hT ht z W c
  have np : 0<(n:ℝ) := by exact_mod_cast hn'
  have hz : 0<z := mul_pos hα (pos_of_mul_pos_right lo np.le)
  have q := quadratic_scaled_le (n:=n) (M:=m n) p (he n) hs hd hb hα hR np lo hi
  have e := g z T hz hT ht
  dsimp only at e
  let H := physicalHartree n (m n) p oneSpring (he n) hs
  have tri (x y v w : ℂ) : ‖x*y-w‖≤‖x*v‖+‖x*(y-v)-w‖ := by
    simpa only [show x*v+(x*(y-v)-w)=x*y-w by ring] using norm_add_le (x*v) (x*(y-v)-w)
  refine ((tri _ _ (quadraticWindow W H z (δ*n) (b*n)) _).trans (add_le_add q e)).trans ?_
  have tp : 0<T := by linarith
  have lp : 0≤Real.log (2+(n:ℝ)) := Real.log_nonneg (by linarith)
  have ep := he n
  rw [mul_add (max D C)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left D C) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right D C) (by positivity))

end
end SlabHeat3D
