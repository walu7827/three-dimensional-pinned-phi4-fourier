import SlabHeat3D.SignedContraction
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
private theorem row_length {G : ℝ} (p : 0≤G) (A : Mat) (a : PairBound A G) (i : J) :
    cLength (A i)≤G := by
  have b := input_row_mass p a (Pi.single i 1)
  rw [←c_length_sq (Pi.single i 1),single_length,one_pow,mul_one] at b
  apply le_of_sq_le_sq _ p
  rw [c_length_sq]
  simpa [Pi.single_apply,ite_mul] using b

/-- Both coordinate types are counted in the numerator and the
denominator is the number of sites. This supplies boundedness for limsup. -/
theorem pair_distance_bound {G : ℝ} (p : 0≤G) (A B : Mat)
    (a : PairBound A G) (b : PairBound B G) :
    hsDistance A B≤Real.sqrt (2*(G+G)^2) := by
  apply Real.sqrt_le_sqrt
  rw [normalizedHSSq,div_le_iff₀ slab_volume_pos]
  have card : (Fintype.card J:ℝ)=2*slabVolume n M := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
    push_cast
    ring
  refine (sum_le_sum (g:=fun _ => (G+G)^2) ?_).trans_eq ?_
  · intro i _
    rw [←c_length_sq]
    exact pow_le_pow_left₀ (coeff_nonneg _)
      ((coeff_sub (A i) (B i)).trans (add_le_add (row_length p A a i) (row_length p B b i))) _
  · rw [sum_const,card_univ,nsmul_eq_mul,card]
    ring

private theorem ordered_small {d e : ℕ → ℕ → ℝ} {K R : ℝ} (k : 0<K)
    (p : ∀ j n,0≤e j n)
    (h : ∀ j,∀ᶠ n in atTop,d j n≤R ∧ e j n≤K*d j n)
    (t : Tendsto (fun j => limsup (d j) atTop) atTop (𝓝 0)) :
    Tendsto (fun j => limsup (e j) atTop) atTop (𝓝 0) := by
  have b (j) : IsBoundedUnder (· ≤ ·) atTop (e j) :=
    isBoundedUnder_of_eventually_le ((h j).mono fun _ a =>
      a.2.trans (mul_le_mul_of_nonneg_left a.1 k.le))
  apply tendsto_order.2
  constructor
  · intro x hx
    refine Eventually.of_forall fun j => hx.trans_le (le_limsup_of_le (b j) ?_)
    intro y hy
    obtain ⟨n,hn⟩ := hy.exists
    exact (p j n).trans hn
  intro x hx
  have a : 0<x/2/K := by positivity
  filter_upwards [t.eventually_lt_const a] with j hj
  refine lt_of_le_of_lt (limsup_le_of_le
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (p j))).isCoboundedUnder_le ?_)
    (half_lt_self hx)
  have u : IsBoundedUnder (· ≤ ·) atTop (d j) :=
    isBoundedUnder_of_eventually_le ((h j).mono fun _ h => h.1)
  filter_upwards [h j,eventually_lt_of_limsup_lt hj u] with n hn hn'
  exact hn.2.trans ((lt_div_iff₀' k).mp hn').le

/-- The approximation degree is sent to infinity after the slab size.
Only the two record legs change in this step of R6 (52). -/
theorem record_approximation {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    (C F : ∀ n, Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ)
    (H : ℕ → ∀ n, Matrix (SlabCoord (Site n (m n))) (SlabCoord (Site n (m n))) ℂ)
    {G : ℝ} (g : 1≤G) (c : ∀ n,PairBound (C n) G) (f : ∀ n,PairBound (F n) G)
    (h : ∀ j,∀ᶠ n in atTop,PairBound (H j n) G)
    (t : Tendsto (fun j => limsup (fun n => hsDistance (F n) (H j n)) atTop) atTop (𝓝 0)) :
    Tendsto (fun j => limsup (fun n => ‖signedContraction (C n) (F n)-
      signedContraction (C n) (H j n)‖) atTop) atTop (𝓝 0) := by
  have p : 0<G := zero_lt_one.trans_le g
  refine ordered_small (R:=Real.sqrt (2*(G+G)^2)) (K:=96*(G^3)^3*G^2*2)
    (by positivity) (fun _ _ => norm_nonneg _) ?_ t
  intro j
  filter_upwards [h j] with n hn
  refine ⟨pair_distance_bound p.le _ _ (f n) hn,?_⟩
  have a := signed_contraction_distance g _ _ _ _ (c n) (f n) (c n) hn
  rw [hs_same (C n)] at a
  exact a.trans_eq (by ring)

end
end SlabHeat3D
