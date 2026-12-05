import SlabHeat3D.PhysicalRootMass
import SlabHeat3D.BareMultiplier
import SlabHeat3D.PacketApproximation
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
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν oneSpring he hs
local notation "K" => physicalHartree n M hν oneSpring he hs
local notation "vH" => hartreeProfile n M hν oneSpring he hs

/-- Complex extension of the existing energy chart, in the order (q,p). -/
def complexChart (W : Matrix I I ℝ) : Matrix J J ℂ := fun a b => (chartEntry W a b:ℂ)

omit [NeZero M] in
theorem chart_transpose {W : Matrix I I ℝ} (h : W.PosDef) :
    (complexChart W)ᵀ=complexChart W := by
  have t : Wᵀ=W := by simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  ext a b
  cases a <;> cases b
  · rename_i i j
    exact congrArg Complex.ofReal (congrArg (fun A : Matrix I I ℝ => A i j) t)
  · rfl
  · rfl
  · simp [complexChart,chartEntry,eq_comm]

/-- Momentum cancels exactly. The denominator is the square root of
the number of sites, even though the chart has twice as many rows. -/
theorem chart_hs_bound :
    hsDistance (complexChart U) (complexChart (bareRoot ν n M))≤
      (3*ε*(1/ν^2)+2*Real.sqrt (1/((n:ℝ)+1)))/ν := by
  rw [hs_distance_formula,cLength,hs_entries_mass]
  simpa only [complexChart,cMass,Fintype.sum_sum_type,chartEntry,sub_self,norm_zero,
    zero_pow (by decide : 2≠0),sum_const_zero,add_zero,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,rootMass,Matrix.sub_apply] using
    physical_root_bound (n:=n) (M:=M) hν he hs

theorem physical_chart_limit {ν ℓ : ℝ} (hν : 0<ν) {ε : ℕ → ℝ}
    (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (m : ℕ → ℕ) [∀ n,NeZero (m n)] :
    Tendsto (fun n => hsDistance
      (complexChart (hartreeEnergyRoot n (m n) hν oneSpring (he n) (hs n)))
      (complexChart (bareRoot ν n (m n)))) atTop (𝓝 0) := by
  have a := (((flight_coupling_limits he scale).1.const_mul 3).mul_const (1/ν^2)).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).sqrt.const_mul 2)
  apply squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => chart_hs_bound hν (he n) (hs n))
  simpa using a.div_const ν

end
end SlabHeat3D
