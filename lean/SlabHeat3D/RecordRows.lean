import SlabHeat3D.FourWaveRegularity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

local notation "M" => Matrix Bool Bool ℂ

private theorem finite_line_rows (C D : SpatialPolynomial) (ν ℓ l q : ℝ) (n : ℕ) (i j : Bool) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → RowTerm),∀ x,
      localBracket (spatialSymbol C) (finiteRecordSymbol D ν ℓ l q n) i j x=
        ∑ r,rowSymbol (T r) x := by
  obtain ⟨ι,u,T,_,h⟩ := bracket_rows (m:=fun a => a+1) (spatial_blocks C)
    (blocks_mul (blocks_mul (spatial_blocks D) (face_blocks ν ℓ l q n)) (spatial_blocks D)) i j
  exact ⟨ι,u,T,h⟩

/-- Reuse the fixed shifts of (52) at each interior position for
every choice of the two distinguished rows in (53). -/
theorem record_rows {ν : ℝ} (p : 0<ν) (u ℓ l q : ℝ) {X : ℝ} (interior : X ∈ Ioo (0:ℝ) 1) :
    ∃ K : ℝ,0≤K ∧ ∀ i j,∃ a : ℕ → Fn,
      RowApprox X K a (recordLine ν u ℓ l q i j) := by
  choose C D c d using fun n : ℕ => spatial_inputs p u
    (show 0<1/((n:ℝ)+1) by positivity)
  obtain ⟨⟨K,k,b⟩,a⟩ := spatial_removal (P:=C) (A:=lineSymbol ν u)
    (line_symbol_cont p u) (fun _ => rfl) c
  obtain ⟨⟨R,r,g⟩,w⟩ := spatial_removal (P:=D) (A:=bareSymbol ν)
    (bare_symbol_cont ν) (fun _ => rfl) d
  obtain ⟨L,h,v⟩ := record_bound p ℓ l q r g id
  have hl := zero_le_one.trans h
  have s (P : SpatialPolynomial) : Continuous (spatialSymbol P) :=
    continuous_matrix (slab_symbol_continuous P.terms)
  have f (n) : Continuous (finiteRecordSymbol (D n) ν ℓ l q n) := by
    have m : Continuous (fun x => (show M from slabSymbol (faceFejer ν ℓ l q n) x)) :=
      continuous_matrix (slab_symbol_continuous _)
    exact ((s _).matrix_mul m).matrix_mul (s _)
  have hx : ∀ᵐ z ∂waveLaw,EntryLimit (fun n => finiteRecordSymbol (D n) ν ℓ l q n (X,z))
      (physicalRecordSymbol ν ℓ l q (X,z)) := by
    have t : ∀ᵐ z ∂waveLaw,(fourier 1 z.1).im≠0 :=
      Measure.quasiMeasurePreserving_fst.ae normal_wave_regular
    filter_upwards [t] with z hz
    have e : EntryLimit (fun n => slabSymbol (faceFejer ν ℓ l q n) (X,z))
        (fun i j => faceMatrixEntry ν ℓ l q i j (X,z)) := by
      intro i j
      simp_rw [face_fejer_value p]
      apply frame_mean_limit zero_le_one (face_matrix_bound p ℓ l q i j)
        (face_entry_measurable p ℓ l q i j) interior
      unfold faceMatrixEntry polarSymbol
      simp only [Fintype.sum_bool]
      have t (s) := face_impact_cont_at p ℓ l q s (x:=(X,z)) hz
      exact (((t true).mul continuousAt_const).mul continuousAt_const).add
        (((t false).mul continuousAt_const).mul continuousAt_const)
    exact entry_product_limit (entry_product_limit (w _) e) (w _)
  refine ⟨(L*K+L*K)*L+(L*K+L*K)*L,by positivity,fun i j =>
    ⟨fun n => localBracket (spatialSymbol (C n)) (finiteRecordSymbol (D n) ν ℓ l q n) i j,
      fun n => bracket_cont (s _) (f n) i j,
      fun n z => bracket_bound h (b n) (v n) i j (X,z),?_,
      fun n => finite_line_rows _ _ _ _ _ _ _ _ _⟩⟩
  filter_upwards [hx,reverse_wave_law.quasiMeasurePreserving.ae hx] with z e t
  exact bracket_limit (a (X,z)) e t i j

end
end SlabHeat3D
