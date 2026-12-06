import SlabHeat3D.UniformPlaneStorage
import SlabHeat3D.TerminalStorageResponse
import SlabHeat3D.TerminalPairBound

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ProbabilityTheory Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

def meanPlaneHeat (n M : ℕ) [NeZero M] (ν g ε : ℝ) (j : Fin n) (T : ℝ≥0) (d : ℝ) :=
  ∫ z,planeHeat g j T (microPath ν g ε d z) ∂preparedLaw n M ν g ε

/-- Actual measuring-plane response with its signed terminal-storage correction. -/
theorem physical_plane_heat_derivative (j : Fin n) (T : ℝ≥0) :
    HasDerivAt (meanPlaneHeat n M ν g ε j T)
      (deriv (meanPhysicalHeat n M ν g ε T) 0 -
       ∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u
        (planeStorage ν g ε j) x ∂gibbs n M ν g ε) 0 := by
  have hQ := physical_heat_correlation_derivative (M:=M) hν hg hε (Nat.zero_lt_of_lt j.isLt) T
  have hW := physical_terminal_storage_response (M:=M) hν hg hε j T
  let c := ∫ x : Phase n M,planeStorage ν g ε j x ∂gibbs n M ν g ε
  have h := (hQ.differentiableAt.hasDerivAt.sub hW).add_const c
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with d hd
  have e := (physical_plane_mean_balance (M:=M) hν hg hε j T (d:=d) (abs_le.mpr ⟨by linarith [hd.1],by linarith [hd.2]⟩)).2
  change meanPhysicalHeat n M ν g ε T d-meanPlaneHeat n M ν g ε j T d= _-c at e
  change meanPlaneHeat n M ν g ε j T d=(meanPhysicalHeat n M ν g ε T d-_)+c
  linarith only [e]

theorem physical_uniform_plane_response (hε1 : ε≤1) (j : Fin n) {T : ℝ≥0} (hT : 0<T) :
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    let V := (∫ z,Q z^2 ∂P)/(2*area M*(T:ℝ))
    |deriv (meanPlaneHeat n M ν g ε j T) 0/(area M*(T:ℝ))-V| ≤
      Real.sqrt (storageVarianceConstant ν g*((n:ℝ)+1)/(T:ℝ)) := by
  let A := area M
  let C := storageVarianceConstant ν g
  let N : ℝ := (n:ℝ)+1
  let B := ∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u
    (planeStorage ν g ε j) x ∂gibbs n M ν g ε
  have hA : 0<A := by unfold A area; have := NeZero.pos M; positivity
  have ht : (0:ℝ)<T := hT
  have hC : 0≤C := storageVarianceConstant_nonneg ν g
  have hN : 0≤N := by dsimp [N]; positivity
  have hq := (physical_net_heat_response (M:=M) hν hg hε (Nat.zero_lt_of_lt j.isLt) hT).1
  have hy := (physical_plane_heat_derivative (M:=M) hν hg hε j T).deriv
  have hB := physical_storage_pairing_bound (M:=M) hν hg hε j hT
  have hV := physical_plane_storage_variance (M:=M) hν hg hε hε1 j
  have card : (Fintype.card (Site n M):ℝ)=N*A := by simp [Site,Fintype.card_prod,N,A,area,pow_two]
  rw [card] at hV
  have hb : |B|≤Real.sqrt ((T:ℝ)*A)*Real.sqrt (N*A*C) :=
    hB.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _))
  dsimp only at hq ⊢
  rw [←hq,hy]
  change |(_-B)/(A*(T:ℝ))-_/(A*(T:ℝ))|≤Real.sqrt (C*N/(T:ℝ))
  rw [sub_div,sub_sub_cancel_left,abs_neg,abs_div,abs_of_pos (mul_pos hA ht)]
  apply (div_le_div_of_nonneg_right hb (mul_pos hA ht).le).trans_eq
  rw [←Real.sqrt_mul (by positivity),← Real.sqrt_sq (mul_pos hA ht).le,←Real.sqrt_div (by positivity)]
  congr 1
  field_simp [hA.ne',ht.ne']

/-- Both terms in the paper's measuring-plane proposition with one constant
depending only on pinning and coupling. -/
theorem physical_uniform_plane_storage (hε1 : ε≤1) (j : Fin n) {T : ℝ≥0} (hT : 0<T) :
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    let Y := fun z : PreparedSample n M => planeHeat g j T (microPath ν g ε 0 z)
    let V := (∫ z,Q z^2 ∂P)/(2*area M*(T:ℝ))
    let F := (∫ z,Y z^2 ∂P)/(2*area M*(T:ℝ))
    let C := storageVarianceConstant ν g
    |deriv (meanPlaneHeat n M ν g ε j T) 0/(area M*(T:ℝ))-V|+
      |Real.sqrt F-Real.sqrt V|≤(Real.sqrt C+Real.sqrt (2*C))*Real.sqrt (((n:ℝ)+1)/(T:ℝ)) := by
  have h := add_le_add (physical_uniform_plane_response (M:=M) hν hg hε hε1 j hT)
    (physical_uniform_plane_fluctuation (M:=M) hν hg hε hε1 j hT)
  apply h.trans_eq
  let C := storageVarianceConstant ν g
  have hC : 0≤C := storageVarianceConstant_nonneg ν g
  change Real.sqrt (C*((n:ℝ)+1)/(T:ℝ))+Real.sqrt (2*C*((n:ℝ)+1)/(T:ℝ))=_
  rw [mul_div_assoc,mul_div_assoc,Real.sqrt_mul hC,Real.sqrt_mul (show 0≤2*C by positivity),add_mul]

end
end SlabHeat3D
