import SlabHeat3D.BracketControl
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "M" => Matrix Bool Bool ℂ
local notation "S" => PacketPoint → M

theorem spatial_removal {A : S} {P : ℕ → SpatialPolynomial}
    (c : ∀ i j,Continuous (fun x => A x i j)) (a : ∀ x,A x=A (0,x.2))
    (h : ∀ n x i j,‖A x i j-spatialSymbol (P n) x i j‖≤1/((n:ℝ)+1)) :
    (∃ K : ℝ,0≤K ∧ ∀ n x,EntryBound (spatialSymbol (P n) x) K) ∧
    ∀ x,EntryLimit (fun n => spatialSymbol (P n) x) (A x) := by
  constructor
  · have r (v : Bool × Bool) : ∃ B,∀ k : SlabWave,‖A (0,k) v.1 v.2‖≤B := by
      obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn
        ((c v.1 v.2).comp (continuous_const (y:=(0:ℝ)) |>.prodMk
          (continuous_id (X:=SlabWave)))).continuousOn
      exact ⟨B,fun k => b k trivial⟩
    choose B b using r
    obtain ⟨L,t⟩ := Finite.exists_le B
    refine ⟨max 0 L+1,by positivity,fun n x i j => ?_⟩
    have d : ‖A x i j‖≤max 0 L := by
      rw [a x]
      exact (b (i,j) x.2).trans ((t _).trans (le_max_right _ _))
    have u : 1/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by simp)
    have e := (norm_sub_le_norm_sub_add_norm_sub (spatialSymbol (P n) x i j) (A x i j) 0)
    rw [sub_zero,sub_zero,norm_sub_rev,add_comm] at e
    exact e.trans (add_le_add d ((h n x i j).trans u))
  · intro x i j
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_sub_rev _ _).trans_le (h n x i j)) tendsto_one_div_add_atTop_nhds_zero_nat

theorem record_bound {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ)
    {D : ℕ → SpatialPolynomial} {K : ℝ} (k : 0≤K)
    (b : ∀ n x,EntryBound (spatialSymbol (D n) x) K) (j : ℕ → ℕ) :
    ∃ L : ℝ,1≤L ∧ ∀ n x,EntryBound (finiteRecordSymbol (D n) ν ℓ l q (j n) x) L := by
  refine ⟨1+((K*1+K*1)*K+(K*1+K*1)*K),le_add_of_nonneg_right (by positivity),?_⟩
  intro n x i r
  have e : EntryBound (slabSymbol (faceFejer ν ℓ l q (j n)) x) 1 :=
    face_fejer_bound p ℓ l q (j n) x
  exact (entry_product (entry_product (b n x) e) (b n x) i r).trans
    (le_add_of_nonneg_left zero_le_one)

theorem record_limit {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ)
    {D : ℕ → SpatialPolynomial}
    (d : ∀ x,EntryLimit (fun n => spatialSymbol (D n) x) (bareSymbol ν x))
    {j : ℕ → ℕ} (t : Tendsto j atTop atTop) :
    ∀ᵐ X ∂cellLaw,∀ᵐ k ∂waveLaw,
      EntryLimit (fun n => finiteRecordSymbol (D n) ν ℓ l q (j n) (X,k))
        (physicalRecordSymbol ν ℓ l q (X,k)) := by
  filter_upwards [face_wave_limit p ℓ l q] with X a
  filter_upwards [a] with k h
  have e : EntryLimit (fun n => slabSymbol (faceFejer ν ℓ l q (j n)) (X,k))
      (fun i r => faceMatrixEntry ν ℓ l q i r (X,k)) := fun i r => (h i r).comp t
  exact entry_product_limit (entry_product_limit (d _) e) (d _)

end
end SlabHeat3D
