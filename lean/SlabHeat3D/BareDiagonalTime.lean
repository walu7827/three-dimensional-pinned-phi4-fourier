import SlabHeat3D.BareWickLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ

/-- The positive diagonal of the exact frozen Hessian, before identifying
the collision operator. Here f is still the fixed matrix input. -/
def bareDiagonal (ν : ℝ) (f : Sym) (t : ℝ) :=
  barePolarRead (bareOutputSymbol ν f t) true

theorem bare_diagonal_negative (ν : ℝ) (f : Sym) (t : ℝ) (x : PacketPoint) :
    barePolarRead (bareOutputSymbol ν f t) false x=bareDiagonal ν f t (reverseWave x) :=
  bare_polar_reverse (bare_output_reverse ν f t) x

theorem polar_time_integral (A : ℝ → Sym) (L : ℝ) (x : PacketPoint)
    (h : ∀ i j,Continuous (Function.uncurry (fun t z => A t z i j))) :
    barePolarRead (fun z i j => ∫ t in Ioc 0 L,A t z i j) true x=
      ∫ t in Ioc 0 L,barePolarRead (A t) true x := by
  let g := fun i j t => conj (energyPolar true i)*A t x i j*energyPolar true j
  have a (i j) : IntegrableOn (g i j) (Ioc 0 L) := by
    have c := (h i j).comp (show Continuous (fun t : ℝ => (t,x)) from continuous_id.prodMk continuous_const)
    exact ((continuous_const.mul c).mul continuous_const).integrableOn_Ioc
  change _=∫ t in Ioc 0 L,∑ i,∑ j,g i j t
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => a i j))]
  simp_rw [integral_finset_sum _ (fun j _ => a _ j)]
  simp only [g,integral_mul_const,integral_const_mul,barePolarRead]

theorem bare_diagonal_time {ν : ℝ} (hν : 0<ν) (L : ℝ) {f : Sym}
    (hf : ∀ i j,Continuous (fun x => f x i j)) (x : PacketPoint) :
    barePolarRead (bareIntegralSymbol ν L f) true x=∫ t in Ioc 0 L,bareDiagonal ν f t x := by
  exact polar_time_integral (bareOutputSymbol ν f) L x
    (fun i j => (bare_output_approx hν L hf i j).exactCont)

theorem polar_slice_trace (A : ℝ → Sym)
    (a : ∀ i j,Continuous (Function.uncurry (fun t z => A t z i j)))
    (t X : ℝ) (e : ∀ x i j,A t (reverseWave x) j i=A t x i j)
    {h : PacketPoint → ℂ} (c : Continuous h) :
    (1/2:ℂ)*(∫ k,bareTrace h (A t) (X,k) ∂waveLaw)=
      ∫ k,h (X,k)*barePolarRead (A t) true (X,k) ∂waveLaw := by
  have b (i j) : Continuous (fun x => A t x i j) :=
    (a i j).comp (continuous_const.prodMk continuous_id)
  exact bare_trace_read e h X (bare_wave_integrable
    ((c.mul (bare_polar_cont b true)).comp (continuous_const.prodMk continuous_id)))

theorem bare_diagonal_trace {ν : ℝ} (hν : 0<ν) {f : Sym}
    (hf : ∀ i j,Continuous (fun x => f x i j)) (t X : ℝ)
    {h : PacketPoint → ℂ} (c : Continuous h) :
    (1/2:ℂ)*(∫ k,bareTrace h (bareOutputSymbol ν f t) (X,k) ∂waveLaw)=
      ∫ k,h (X,k)*bareDiagonal ν f t (X,k) ∂waveLaw := by
  exact polar_slice_trace (bareOutputSymbol ν f)
    (fun i j => (bare_output_approx hν 0 hf i j).exactCont) t X (bare_output_reverse ν f t) c

theorem bare_polar_error {A B : Sym} {x : PacketPoint} {r : ℝ}
    (a : ∀ i j,‖A x i j-B x i j‖≤r) :
    ‖barePolarRead A true x-barePolarRead B true x‖≤4*r := by
  have p (u : Bool) : ‖energyPolar true u‖≤1 := by
    have h : 1≤Real.sqrt 2 := by norm_num
    unfold energyPolar
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_one (by positivity)]
    cases u <;> simp [h]
  unfold barePolarRead
  simp only [←sum_sub_distrib,←sub_mul,←mul_sub]
  rw [show 4*r=∑ _ : Bool,∑ _ : Bool,r by simp only [Fintype.sum_bool]; ring]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (by positivity) (p j)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (p i)).trans (a i j))

end
end SlabHeat3D
