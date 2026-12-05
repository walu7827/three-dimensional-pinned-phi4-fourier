import SlabHeat3D.ShortIntegratedGap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Sq" => Matrix J J ℂ

theorem shift_weight_gap {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ∀ i,0≤w i)
    (s : ∑ i,w i=1) (A : Sq) (D : ι → Sq) {e : ℝ}
    (h : ∀ i,w i≠0 → hsDistance A (D i)≤e) :
    hsDistance A (fun a b => ∑ i,(w i:ℂ)*D i a b)≤e := by
  have r (t : Finset ι) : rowGap V (fun a b => ∑ i ∈ t,(w i:ℂ)*A a b)
      (fun a b => ∑ i ∈ t,(w i:ℂ)*D i a b)≤∑ i ∈ t,w i*e := by
    classical
    induction t using Finset.induction_on with
    | empty => simp [rowGap,rowHS,cLength,cMass]
    | @insert i t hi ih =>
      simp only [sum_insert hi]
      apply row_gap_add _ ih
      by_cases q : w i=0
      · simp [q,rowGap,rowHS,cLength,cMass]
      have b := row_gap_scale ((short_square_gap A (D i)).le.trans (h i q)) (w i:ℂ)
      rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p i)] at b
  have u : ∑ i,(w i:ℂ)=1 := by exact_mod_cast s
  have b := r univ
  simp only [←sum_mul,u,s,one_mul] at b
  exact (short_square_gap _ _).symm.le.trans b

theorem shift_integral_gap {ι : Type} [Fintype ι] {L e : ℝ} (p : 0≤L)
    (A : ℝ → Sq) (a : ∀ i j,Continuous (fun t => A t i j))
    (D : ι → Sq) (w : ι → ℝ → ℝ) (c : ∀ i,Continuous (w i)) (q : ∀ i t,0≤w i t)
    (s : ∀ t ∈ Icc (0:ℝ) L,∑ i,w i t=1)
    (h : ∀ t ∈ Icc (0:ℝ) L,∀ i,w i t≠0 → hsDistance (A t) (D i)≤e) :
    hsDistance (fun a b => ∫ t in Ioc 0 L,A t a b)
      (fun a b => ∑ i,(∫ t in Ioc 0 L,(w i t:ℂ))*D i a b)≤L*e := by
  have b (i : ι) (x y : J) : Continuous (fun t => (w i t:ℂ)*D i x y) :=
    (Complex.continuous_ofReal.comp (c i)).mul continuous_const
  have eq (x y : J) : (∫ t in Ioc 0 L,∑ i,(w i t:ℂ)*D i x y)=
      ∑ i,(∫ t in Ioc 0 L,(w i t:ℂ))*D i x y := by
    rw [integral_finset_sum _ (fun i _ => (b i x y).integrableOn_Ioc)]
    simp only [integral_mul_const]
  simp_rw [←eq]
  exact short_integral_gap p a (fun x y => continuous_finset_sum _ (fun i _ => b i x y))
    (fun t ht => shift_weight_gap _ (fun i => q i t) (s t ht) (A t) D (h t ht))

end
end SlabHeat3D
