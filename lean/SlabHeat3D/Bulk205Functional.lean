import SlabHeat3D.Bulk205Spectrum
import SlabHeat3D.Bulk205Boundary
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "I" => Site n M
local notation "Mat" => Matrix I I ℝ
local notation "K" => physicalHartree n M p zero_le_one a s

open scoped MatrixOrder

theorem open_spectrum205 : spectrum ℝ K ⊆ interval205 ν := by
  intro x hx
  have q := spectrum192 p a s hx
  exact ⟨q.1,q.2.trans (by linarith)⟩

theorem stiff_norm205 {A : Mat} (h : A.PosDef) (q : spectrum ℝ A ⊆ interval205 ν) :
    ‖A‖≤forwardCost ν 1^2+4 := by
  have v := spectral205 h (continuousOn_id (s:=spectrum ℝ A))
    (by positivity : 0<forwardCost ν 1^2+4) (fun x hx => by
      rw [id_eq,abs_of_nonneg ((sq_nonneg _).trans (q hx).1)]
      exact (q hx).2)
  unfold id at v
  rwa [cfc_id' ℝ A h.isHermitian.isSelfAdjoint] at v

theorem polynomial205 {f : ℝ → ℝ} (hf : ContinuousOn f (interval205 ν)) {δ : ℝ} (hd : 0<δ) :
    ∃ P : Polynomial ℝ,∀ (n M : ℕ) [NeZero M] (A : Matrix (Site n M) (Site n M) ℝ),
      A.PosDef → spectrum ℝ A ⊆ interval205 ν → ‖cfc f A-Polynomial.aeval A P‖≤δ := by
  unfold interval205 at hf ⊢
  obtain ⟨P,h⟩ := exists_polynomial_near_of_continuousOn _ _ _ hf δ hd
  refine ⟨P,?_⟩
  intro n M _ A ha q
  rw [←cfc_polynomial P _ ha.isHermitian.isSelfAdjoint,←cfc_sub _ _ _ (hf.mono q) P.continuous.continuousOn]
  refine spectral205 ha ((hf.mono q).sub P.continuous.continuousOn) hd fun x hx => ?_
  rw [abs_sub_comm]
  exact (h x (q hx)).le

theorem root205 {A : Mat} (h : A.PosDef) : CFC.sqrt A=cfc Real.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt _ h.posSemidef.nonneg,cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]

include p in
theorem inverse205 {A : Mat} (h : A.PosDef) (q : spectrum ℝ A ⊆ interval205 ν) :
    (CFC.sqrt A)⁻¹=cfc (fun x => (Real.sqrt x)⁻¹) A := by
  have nz : ∀ x ∈ spectrum ℝ A,Real.sqrt x≠0 :=
    fun _ hx => (Real.sqrt_pos_of_pos ((sq_pos_of_pos p).trans_le (q hx).1)).ne'
  rw [Matrix.nonsing_inv_eq_ringInverse,root205 h,cfc_inv Real.sqrt A nz
    Real.continuous_sqrt.continuousOn h.isHermitian.isSelfAdjoint]

end
end SlabHeat3D.EulerSum
