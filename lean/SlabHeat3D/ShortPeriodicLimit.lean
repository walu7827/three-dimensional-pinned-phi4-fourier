import SlabHeat3D.ShortPeriodicRead
import SlabHeat3D.SlabPolynomialBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open scoped Matrix SchwartzMap
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n))
local notation "J" => (fun n => SlabCoord (Site n (m n)))
include scale

/-- R13 (113) inside (115). First take the board limit at fixed polynomial.
Only its own chart and propagation errors use the polynomial's operator bound. -/
theorem short_periodic_limit {B L K : ℝ} (hb : 0≤B) (hl : 0≤L) (η : ℝ)
    (A : ∀ n,J n → J n → ℂ) {ι : ℕ → Type*} [∀ j,Fintype (ι j)] (P : ∀ j,ι j → SlabMode)
    (k : 0≤K) (a : ∀ᶠ n in atTop,PairBound (A n) K)
    {w : ℕ → ℝ}
    (g : ∀ j,Tendsto (fun n => hsDistance (A n) (slabQuantize (P j))) atTop (𝓝 (w j)))
    (z : Tendsto w atTop (𝓝 0)) :
    ∀ r : ℝ,0<r → ∀ᶠ j in atTop,∀ᶠ n in atTop,
      shortTestGap (U n) ν (ε n) B L (η/n) (A n) (slabQuantize (P j))<r := by
  intro r rp
  have outer := ((z.const_mul (shortInputCost ν)).const_mul L).const_mul (max 1 (shortSourceCost ν B))
  simp only [mul_zero] at outer
  have freq : Tendsto (fun n : ℕ => η/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have cov := (((flight_coupling_limits he scale).1.add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt).const_mul
      (shortCovarianceCost ν*(1+L)))
  simp only [Real.sqrt_zero,add_zero,mul_zero] at cov
  filter_upwards [outer.eventually_lt_const rp] with j small
  obtain ⟨C,c,d⟩ := slab_quantize_bound (P j)
  let F := fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
    shortTestBound ν B L K C x.1.1 x.1.2 x.2.1 x.2.2
  have cont : Continuous F := by
    unfold F shortTestBound shortPeriodicCost
    dsimp only
    fun_prop
  have t := (cont.tendsto ((0,w j),0,0)).comp
    ((freq.prodMk_nhds (g j)).prodMk_nhds ((physical_chart_limit hν he hs scale m).prodMk_nhds cov))
  have lim : F ((0,w j),0,0)<r := by
    simpa [F,shortTestBound,shortPeriodicCost] using small
  filter_upwards [t.eventually_lt_const lim,a,eventually_gt_atTop 0] with n b op hn
  exact (short_periodic_read hν (he n) (hs n) hn hb hl k c (η/n) op
    (D:=slabQuantize (P j)) (matrix_pair_of_action (d n (m n)))).trans_lt b

/-- The small-coupling chart is needed only eventually. Transfer both
tests back to the original sequence, including the coupling in the source. -/
theorem short_periodic_tail {B L η r : ℝ}
    (A : ∀ n,Matrix (Site n (m n)) (Site n (m n)) ℝ → J n → J n → ℂ)
    (D : ℕ → ∀ n,Matrix (J n) (J n) ℂ)
    (aux : ∀ (e : ℕ → ℝ) (p : ∀ n,0≤e n) (s : ∀ n,3*e n<ν^4),
      Tendsto (fun n : ℕ => (n:ℝ)*e n^2) atTop (𝓝 ℓ) →
      ∀ᶠ j in atTop,∀ᶠ n in atTop,
        let H := hartreeEnergyRoot n (m n) hν zero_le_one (p n) (s n)
        shortTestGap H ν (e n) B L (η/n) (A n H) (D j n)<r) :
    ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let H := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
      shortTestGap H ν (ε n) B L (η/n) (A n H) (D j n)<r := by
  have t := (flight_coupling_limits he scale).1.const_mul (3:ℝ)
  rw [mul_zero] at t
  have small := t.eventually_lt_const (by positivity : 0<ν^4)
  let e := fun n => if 3*ε n<ν^4 then ε n else 0
  have p (n) : 0≤e n := by unfold e; split; exact he n; exact le_rfl
  have s (n) : 3*e n<ν^4 := by
    unfold e
    split
    · assumption
    · rw [mul_zero]; positivity
  have same (n : ℕ) (a b : ℝ) (h : a=b) (pa : 0≤a) (pb : 0≤b)
      (sa : 3*a<ν^4) (sb : 3*b<ν^4) :
      hartreeEnergyRoot n (m n) hν zero_le_one pa sa=
      hartreeEnergyRoot n (m n) hν zero_le_one pb sb := by subst b; rfl
  filter_upwards [aux e p s (scale.congr' (small.mono fun n h => by simp [e,h]))] with j u
  filter_upwards [small,u] with n h v
  refine ⟨h,?_⟩
  dsimp only at v ⊢
  have eq : e n=ε n := if_pos h
  rw [same n _ _ eq (p n) (he n) (s n) h,eq] at v
  exact v

end
end SlabHeat3D
