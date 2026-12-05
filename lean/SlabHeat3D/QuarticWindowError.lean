import SlabHeat3D.NativeAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)

private theorem collect_cost {a b c D S x y v : ℝ} (pa : 0≤a) (pb : 0≤b)
    (pc : 0≤c) (ps : 0≤S) (h : S≤D) (px : 0≤x) (py : 0≤y) (pv : 0≤v) :
    S*((a*x+b*y)+a*(c*v))≤D*(a+b+a*c)*(x+y+v) := by
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0≤(a*x+b*y)+a*(c*v))).trans
  rw [mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ (ps.trans h)
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- R5 (40) to (42), quartic part only. The constant precedes all
admissible sequences and the cutoff can vary in the full paper range.
The prefactor counts both end layers. The smallness proof is supplied
eventually, along with integrability of both outer averages. -/
theorem quartic_window_error {ν δ b A ℓ : ℝ} (p : 0<ν) (hd : 0<δ)
    (hb : δ≤b) (ha : 0≤A) (hl : 0<ℓ) :
    ∃ C : ℝ,0<C ∧
    ∀ (ε : ℕ → ℝ) (m : ℕ → ℕ) [∀ n,NeZero (m n)] (he : ∀ n,0≤ε n),
      Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ) →
      (∀ᶠ n : ℕ in atTop,(n:ℝ)≤A*m n) →
      ∀ᶠ n : ℕ in atTop,∃ hs : 3*ε n<ν^4,∀ z T : ℝ,0<z → 1≤T → T≤δ*n →
        let W := hartreeEnergyRoot n (m n) p oneSpring (he n) hs
        let H := physicalHartree n (m n) p oneSpring (he n) hs
        let f := recordInner W H
        let g := periodicInner ν W T
        let S : ℝ := ε n^2*((n:ℝ)+1)
        RecordIntegrable z (δ*n) (b*n) f ∧ RecordIntegrable z (δ*n) (b*n) g ∧
        ‖(S:ℂ)*recordAverage z (δ*n) (b*n) f-(S:ℂ)*recordAverage z (δ*n) (b*n) g‖≤
          C*(T^(-(1/6):ℝ)+(T+T^2)*(ε n+Real.sqrt (1/((n:ℝ)+1)))+
            T/n*Real.log (2+n)) := by
  obtain ⟨E,K,hE,hE',hk,h⟩ := native_average_comparison p hd hb ha
  have q := short_contraction_cost_nonneg ν
  refine ⟨(ℓ+1)*(12*K+shortContractionCost ν+12*K*(20/δ+40)),by positivity,?_⟩
  intro ε m inst he scale aspect
  have t := (flight_coupling_limits he scale).1
  have r : Tendsto (fun n : ℕ => ε n^2*((n:ℝ)+1)) atTop (𝓝 ℓ) := by
    have v := scale.add (t.pow 2)
    simp only [zero_pow (by decide : 2≠0),add_zero] at v
    exact v.congr fun n => by ring
  filter_upwards [t.eventually_le_const hE,r.eventually_le_const (by linarith : ℓ<ℓ+1),
    aspect,eventually_gt_atTop 0] with n en sn an hn
  have hs : 3*ε n<ν^4 := lt_of_le_of_lt (by linarith only [en]) hE'
  refine ⟨hs,?_⟩
  intro z T hz hT le W H f g S
  obtain ⟨i,j,k⟩ := h n (m n) hn an (ε n) (he n) en hs z T hz hT le
  refine ⟨i,j,?_⟩
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have tp := zero_lt_one.trans_le hT
  have sp : 0≤S := by unfold S; positivity
  have v : 0≤Real.log (2+(n:ℝ)) := Real.log_nonneg (by linarith)
  have a := Real.rpow_le_rpow_of_nonpos tp (le_add_of_nonneg_left zero_le_one)
    (by norm_num : -(1/6:ℝ)≤0)
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sp]
  refine (mul_le_mul_of_nonneg_left k sp).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left a (by positivity : 0≤12*K)) le_rfl) le_rfl) sp).trans ?_
  have ep := he n
  rw [mul_assoc (shortContractionCost ν) (T+T^2)]
  exact collect_cost (a:=12*K) (c:=20/δ+40) (x:=T^(-(1/6):ℝ))
    (y:=(T+T^2)*(ε n+Real.sqrt (1/((n:ℝ)+1))))
    (v:=T/(n:ℝ)*Real.log (2+n)) (by positivity) q (by positivity) sp sn
    (by positivity) (by positivity) (by positivity)

end
end SlabHeat3D
