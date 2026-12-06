import SlabHeat3D.SpatialRemoval
import SlabHeat3D.ContractionDominated
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
local notation "M" => Matrix Bool Bool ℂ
local notation "S" => PacketPoint → M

private theorem bracket_slices {c f : ℕ → S} {C F : S} {K L : ℝ}
    (k : 0≤K) (l : 1≤L)
    (a : ∀ n,Continuous (c n)) (b : ∀ n,Continuous (f n))
    (u : ∀ n x,EntryBound (c n x) K) (v : ∀ n x,EntryBound (f n x) L)
    (d : ∀ x,EntryLimit (fun n => c n x) (C x))
    (e : ∀ᵐ X ∂cellLaw,∀ᵐ z ∂waveLaw,EntryLimit (fun n => f n (X,z)) (F (X,z))) :
    ∀ᵐ X ∂cellLaw,∀ i j,SliceControl X ((L*K+L*K)*L+(L*K+L*K)*L)
      (fun n => localBracket (c n) (f n) i j) (localBracket C F i j) := by
  have hl := zero_le_one.trans l
  filter_upwards [e] with X hx
  intro i j
  apply wave_slice (by positivity)
    (fun n => (bracket_cont (a n) (b n) i j).comp (continuous_const.prodMk continuous_id))
    (fun n z => bracket_bound l (u n) (v n) i j (X,z))
  filter_upwards [hx,reverse_wave_law.quasiMeasurePreserving.ae hx] with z h g
  exact bracket_limit (d (X,z)) h g i j

/-- R6 (52), removal on the continuum side. Both records use the
same face polynomial order and the same X. No uniform convergence
at the face discontinuities is needed. -/
theorem remove_local_polynomials {ν : ℝ} (p : 0<ν) (u ℓ l q : ℝ)
    {C D : ℕ → SpatialPolynomial}
    (c : ∀ n x i j,‖lineSymbol ν u x i j-spatialSymbol (C n) x i j‖≤1/((n:ℝ)+1))
    (d : ∀ n x i j,‖bareSymbol ν x i j-spatialSymbol (D n) x i j‖≤1/((n:ℝ)+1))
    {j : ℕ → ℕ} (t : Tendsto j atTop atTop) :
    Integrable (localContraction (lineSymbol ν u) (physicalRecordSymbol ν ℓ l q)) cellLaw ∧
    Tendsto (fun n => ∫ X in (0:ℝ)..1,localContraction (spatialSymbol (C n))
      (finiteRecordSymbol (D n) ν ℓ l q (j n)) X) atTop
      (𝓝 (∫ X in (0:ℝ)..1,localContraction (lineSymbol ν u)
        (physicalRecordSymbol ν ℓ l q) X)) := by
  obtain ⟨⟨K,k,b⟩,a⟩ := spatial_removal (A:=lineSymbol ν u) (line_symbol_cont p u) (fun _ => rfl) c
  obtain ⟨⟨R,r,g⟩,w⟩ := spatial_removal (A:=bareSymbol ν) (bare_symbol_cont ν) (fun _ => rfl) d
  obtain ⟨L,h,v⟩ := record_bound p ℓ l q r g j
  have s (P : SpatialPolynomial) : Continuous (spatialSymbol P) :=
    continuous_matrix (slab_symbol_continuous P.terms)
  have f (n) : Continuous (finiteRecordSymbol (D n) ν ℓ l q (j n)) := by
    have m : Continuous (fun x => (show M from slabSymbol (faceFejer ν ℓ l q (j n)) x)) :=
      continuous_matrix (slab_symbol_continuous _)
    exact ((s _).matrix_mul m).matrix_mul (s _)
  exact contraction_dominated (fun n => finite_local_cont (C n) (D n) ν ℓ l q (j n))
    (bracket_slices k h (fun n => s (C n)) f b v a (record_limit p ℓ l q w t))

end
end SlabHeat3D
