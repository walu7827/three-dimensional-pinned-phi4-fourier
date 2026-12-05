import SlabHeat3D.InitialTriple
import SlabHeat3D.IntegratedFeatures
import SlabHeat3D.TrackCompact
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
open Set
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

def initialThree (B : Mat) (i : I) (z : J × J × J) (s : ℝ) :=
  initialReading B s i z.1*initialReading B s i z.2.1*initialReading B s i z.2.2

def stationaryCube (B : Mat) (i j : I) (z : ℝ × ℝ) :=
  lagCov B (z.1-z.2) i j ^ 3

def projectedCube (B : Mat) (i j : I) (z : ℝ × ℝ) :=
  projectedLag B z.1 z.2 i j ^ 3

theorem initial_reading_cont (B : Mat) (i : I) : Continuous (fun s => initialReading B s i) :=
  continuous_iff_continuousAt.mpr (fun t => (one_coefficient_flow_derivative B _ t).continuousAt)

theorem initial_three_cont (B : Mat) (i : I) (z : J × J × J) :
    Continuous (initialThree B i z) := by
  have h := initial_reading_cont B i
  unfold initialThree
  fun_prop

theorem stationary_cube_cont (B : Mat) (i j : I) : Continuous (stationaryCube B i j) :=
  ((lag_continuous B i j).comp (continuous_fst.sub continuous_snd)).pow 3

theorem projected_cube_cont (B : Mat) (i j : I) : Continuous (projectedCube B i j) := by
  have a := initial_reading_cont B i
  have b := initial_reading_cont B j
  unfold projectedCube projectedLag dotProduct
  fun_prop

theorem projected_three_integral {b : Site n M → ℝ → ℝ} (hb : ∀ i,MemLp (b i) 2 μ) (B : Mat) :
    (∑ x,(∫ s,weightedFeature b (initialThree B) x s ∂μ)^2)=
      ∫ z,weightedLagForm b (projectedCube B) z ∂(μ).prod μ := by
  rw [integrated_features hb _ (initial_three_cont B)]
  have e : projectedCube B = fun i j p => ∑ x,initialThree B i x p.1*initialThree B j x p.2 := by
    funext i j p
    exact triple_dot_feature _ _
  rw [e]

/-- R19 (167) and R20 (177). Project only the three new legs back to
time zero. Each real coordinate of the remaining tensor may vary in L². -/
theorem stationary_three_integral (hR : 0<R) {b : Site n M → ℝ → ℝ} (hb : ∀ i,MemLp (b i) 2 μ) :
    (∑ x,(∫ s,weightedFeature b (initialThree U) x s ∂μ)^2)≤
      ∫ z,weightedLagForm b (stationaryCube U) z ∂(μ).prod μ := by
  let L := fun i j p => stationaryCube U i j p - projectedCube U i j p
  have sym (i j : I) (s t : ℝ) : L i j (s,t)=L j i (t,s) := by
    simp only [L,stationaryCube,projectedCube,projectedLag]
    rw [lag_swap U s t i j,dotProduct_comm]
  have pos (k : ℕ) (t : Fin k → ℝ) (ht : ∀ a,0≤t a) :
      0≤∑ a,∑ c,weightedLagForm b L (t a,t c) := by
    have p := stationary_three_projection hν hg he hs (fun a : Fin k × I => t a.1)
      Prod.snd (fun a => ht a.1) (fun a => b a.2 (t a.1))
    rw [Fintype.sum_prod_type] at p
    simp_rw [show ∀ f : Fin k × I → ℝ,(∑ x,f x)=∑ a,∑ i,f (a,i) from fun f => Fintype.sum_prod_type f] at p
    refine le_trans p (le_of_eq (sum_congr rfl fun a _ => ?_))
    unfold weightedLagForm
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      by simp only [L,stationaryCube,projectedCube]; ring
  have h := lag_weighted_nonneg hR hb
    (fun i j => (stationary_cube_cont U i j).sub (projected_cube_cont U i j)) sym pos
  have e : weightedLagForm b L = fun z =>
      weightedLagForm b (stationaryCube U) z-weightedLagForm b (projectedCube U) z := by
    funext z; simp only [weightedLagForm,L,mul_sub,sum_sub_distrib]
  change 0≤∫ z,weightedLagForm b L z ∂(μ).prod μ at h
  rw [e,integral_sub (lag_product_integrable hb (stationary_cube_cont U))
    (lag_product_integrable hb (projected_cube_cont U)),sub_nonneg] at h
  rw [projected_three_integral hb]
  exact h
end
end SlabHeat3D
