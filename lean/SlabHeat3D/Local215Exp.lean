import SlabHeat3D.Local215Rows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {ι : Type} [Fintype ι]
local notation "G" => Matrix ι ι ℝ
variable {d : ι → ι → ℝ} {t L R : ℝ} {A B : Matrix ι ι ℝ}

variable [DecidableEq ι]

omit [DecidableEq ι] in
private theorem limit_rows215 {X : ℕ → G} {c : ℕ → ℝ}
    (h : ∀ i j,Tendsto (fun m => X m i j) atTop (𝓝 (A i j)))
    (g : Tendsto c atTop (𝓝 L)) (b : ∀ m,rows215 d t (X m) (c m)) :
    rows215 d t A L := by
  intro i
  exact le_of_tendsto_of_tendsto' (tendsto_finset_sum univ fun j _ =>
    (h i j).abs.mul_const (Real.exp (t*d i j))) g (fun m => b m i)

/-- Absolute row and column control of the exponential follows by
summing the matrix series with the same spatial weight at every power. -/
theorem both215.exp (z : ∀ i,d i i=0) (tri : ∀ i j k,d i k≤d i j+d j k)
    (tp : 0≤t) (h : both215 d t A L) :
    both215 d t (NormedSpace.exp A) (Real.exp L) := by
  have pow (m : ℕ) : both215 d t (A^m) (L^m) := by
    induction m with
    | zero => simpa using (one215 (t:=t) z)
    | succ m ih => rw [pow_succ,pow_succ]; exact both215.mul tri tp ih h
  let X := fun m => ∑ i ∈ Finset.range m,(i.factorial:ℝ)⁻¹ • A^i
  let c := fun m => ∑ i ∈ Finset.range m,(i.factorial:ℝ)⁻¹ • L^i
  have bound (m : ℕ) : both215 d t (X m) (c m) := by
    unfold X c
    induction m with
    | zero =>
      simp only [range_zero,sum_empty]
      exact ⟨le_rfl,fun i => by simp,fun i => by simp⟩
    | succ m ih =>
      rw [sum_range_succ,sum_range_succ]
      apply ih.add
      simpa only [abs_of_nonneg (by positivity : 0≤(m.factorial:ℝ)⁻¹),smul_eq_mul] using
        (pow m).scale (m.factorial:ℝ)⁻¹
  have hx : Tendsto X atTop (𝓝 (NormedSpace.exp A)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) A).tendsto_sum_nat
  have hc : Tendsto c atTop (𝓝 (Real.exp L)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) L).tendsto_sum_nat
  have e (i j : ι) : Tendsto (fun m => X m i j) atTop (𝓝 (NormedSpace.exp A i j)) :=
    (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous).tendsto _).comp hx
  exact ⟨(Real.exp_pos _).le,limit_rows215 e hc (fun m => (bound m).2.1),
    limit_rows215 (X:=fun m => (X m)ᵀ) (fun i j => e j i) hc (fun m => (bound m).2.2)⟩

end
end SlabHeat3D.EulerSum
