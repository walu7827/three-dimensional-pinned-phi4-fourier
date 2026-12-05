import SlabHeat3D.BareSymbolApprox
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "Poly₀" => SpatialPolynomial → SpatialPolynomial → SpatialPolynomial → PacketPoint → ℂ

theorem bare_weighted_time {L e : ℝ} (p : 0≤L) (a : ℝ → ℂ) (c : Continuous a)
    {ι : Type} [Fintype ι] (w : ι → ℝ → ℝ) (cw : ∀ i,Continuous (w i))
    (q : ∀ i t,0≤w i t) (s : ∀ t ∈ Icc (0:ℝ) L,∑ i,w i t=1) (b : ι → ℂ)
    (h : ∀ t ∈ Icc (0:ℝ) L,∀ i,w i t≠0 → ‖a t-b i‖≤e) :
    ‖(∫ t in Ioc 0 L,a t)-∑ i,(∫ t in Ioc 0 L,(w i t:ℂ))*b i‖≤e*L := by
  have ci (i) : Continuous (fun t => (w i t:ℂ)*b i) :=
    (Complex.continuous_ofReal.comp (cw i)).mul continuous_const
  have eq : (∫ t in Ioc 0 L,∑ i,(w i t:ℂ)*b i)=∑ i,(∫ t in Ioc 0 L,(w i t:ℂ))*b i := by
    rw [integral_finset_sum _ (fun i _ => (ci i).integrableOn_Ioc)]
    simp only [integral_mul_const]
  rw [←eq,←integral_sub c.integrableOn_Ioc
    (continuous_finset_sum _ (fun i _ => ci i)).integrableOn_Ioc]
  have bound (t) (ht : t ∈ Ioc (0:ℝ) L) : ‖a t-∑ i,(w i t:ℂ)*b i‖≤e := by
    have v : t ∈ Icc (0:ℝ) L := ⟨ht.1.le,ht.2⟩
    have z : ∑ i,(w i t:ℂ)=1 := by exact_mod_cast s t v
    rw [show a t-∑ i,(w i t:ℂ)*b i=∑ i,(w i t:ℂ)*(a t-b i) by
      simp only [mul_sub,sum_sub_distrib,←sum_mul,z,one_mul]]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun i => w i t*e) ?_).trans_eq ?_)
    · intro i _
      by_cases u : w i t=0
      · simp [u]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (q i t)]
      exact mul_le_mul_of_nonneg_left (h t v i u) (q i t)
    · rw [←sum_mul,s t v,one_mul]
  simpa only [Real.volume_real_Ioc,sub_zero,max_eq_left p] using
    norm_setIntegral_le_of_norm_le_const (μ:=volume) (measure_Ioc_lt_top) bound

theorem bare_time_approx {ν L : ℝ} (p : 0≤L) {a : Field₀} {b : Poly₀}
    (h : BareApprox ν L a b) (r : ℝ) (rp : 0<r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ {ι : Type} [Fintype ι] {D Z : SpatialPolynomial}
      {X : ι → SpatialPolynomial} {w : ι → ℝ → ℝ},ShiftRule ν L δ D Z X w →
      ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 →
        ‖(∫ t in Ioc 0 L,a t x)-∑ i,(∫ t in Ioc 0 L,(w i t:ℂ))*b D (X i) Z x‖<r := by
  have lp : 0<L+1 := by positivity
  have e : 0<r/(L+1) := div_pos rp lp
  filter_upwards [h.close _ e] with δ v
  intro ι fi D Z X w rule x hx
  refine (bare_weighted_time (e:=r/(L+1)) p (fun t => a t x) (h.exactCont.comp (continuous_id.prodMk continuous_const))
    w rule.cont rule.pos rule.total (fun i => b D (X i) Z x) ?_).trans_lt ?_
  · exact fun t ht i u => v t ht D (X i) Z ⟨rule.chart,rule.line i t u,rule.zero⟩ x hx
  · exact (mul_lt_mul_of_pos_left (lt_add_one L) e).trans_eq (div_mul_cancel₀ _ lp.ne')

end
end SlabHeat3D
