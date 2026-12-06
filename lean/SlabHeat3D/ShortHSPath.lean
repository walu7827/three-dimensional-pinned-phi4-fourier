import SlabHeat3D.ShortPropagator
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
local notation "RM" => Matrix J J ℝ
local notation "Root" => Matrix I I ℝ
local notation "V" => slabVolume n M
theorem real_hs_formula (A D : RM) :
    hsDistance (complexStiffness A) (complexStiffness D)=
      (Real.sqrt V)⁻¹*legLength (fun z : J × J => A z.1 z.2-D z.1 z.2) := by
  rw [hs_distance_formula]
  simp only [complexStiffness,cLength,cMass,hsEntries,Matrix.map_apply,Complex.ofRealHom_eq_coe,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,legLength,legMass]

private theorem path_length {Z : Type*} [Fintype Z] (x y : ℝ → Z → ℝ)
    (d : ∀ s i,HasDerivAt (fun t => x t i) (y s i) s) {u : ℝ} (hu : 0<u) :
    ∃ s ∈ Set.Ioo 0 u, legLength (x u-x 0)≤u*legLength (y s) := by
  let w := x u-x 0
  have a (s : ℝ) : HasDerivAt (fun t => w ⬝ᵥ x t) (w ⬝ᵥ y s) s :=
    HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => (d s i).const_mul (w i)
  obtain ⟨s,hs,k⟩ := exists_hasDerivAt_eq_slope _ _ hu
    (continuous_iff_continuousAt.mpr fun s => (a s).continuousAt).continuousOn (fun s _ => a s)
  refine ⟨s,hs,?_⟩
  change w ⬝ᵥ y s=(w ⬝ᵥ x u-w ⬝ᵥ x 0)/(u-0) at k
  rw [sub_zero,←dotProduct_sub,eq_div_iff hu.ne'] at k
  have e : legLength w^2=w ⬝ᵥ (x u-x 0) := by
    rw [leg_length_sq]
    simp only [legMass,dotProduct,sq,w,Pi.sub_apply]
  rcases (Real.sqrt_nonneg (legMass w)).eq_or_lt with z|z
  · exact (show legLength w=0 from z.symm).trans_le (mul_nonneg hu.le (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0<legLength w from z)
  change legLength w*legLength w≤_
  rw [←sq,e,←k]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_leg_dot_le w (y s))) hu.le).trans_eq
    (by ring)

/-- Bound the single Duhamel integral by differentiating its primitive
against the full endpoint difference. The same source time serves the
whole matrix, so no dimension factor is lost. -/
theorem short_hs_path (X Y Z : ℝ → RM)
    (d : ∀ s i j,HasDerivAt (fun t => X t i j) (Y s i j-Z s i j) s)
    {u R : ℝ} (hu : 0≤u)
    (h : ∀ s ∈ Set.Icc 0 u,hsDistance (complexStiffness (Y s)) (complexStiffness (Z s))≤R) :
    hsDistance (complexStiffness (X u)) (complexStiffness (X 0))≤u*R := by
  rcases hu.eq_or_lt with e|e
  · subst u
    rw [hs_same,zero_mul]
  obtain ⟨s,hs,b⟩ := path_length (fun t (z : J × J) => X t z.1 z.2)
    (fun t z => Y t z.1 z.2-Z t z.1 z.2) (fun t z => d t z.1 z.2) e
  have k := h s ⟨hs.1.le,hs.2.le⟩
  rw [real_hs_formula] at k ⊢
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0≤(Real.sqrt V)⁻¹)).trans
    ((le_of_eq (mul_left_comm _ _ _)).trans (mul_le_mul_of_nonneg_left k hu))

end
end SlabHeat3D
