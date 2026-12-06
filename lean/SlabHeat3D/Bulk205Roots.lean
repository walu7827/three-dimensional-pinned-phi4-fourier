import SlabHeat3D.Bulk205Functional
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- A single point in the compact-time comparison. The filter below
only sends ε to zero, uniformly in the board and the time in [0,R]. -/
structure Sample205 (ν R : ℝ) where
  n : ℕ
  M : ℕ
  nz : NeZero M
  ε : ℝ
  p : 0<ν
  a : 0≤ε
  s : 3*ε<ν^4
  t : ℝ
  ht : t ∈ Icc (0:ℝ) R

attribute [instance] Sample205.nz

variable {ν R : ℝ} (p : 0<ν)
set_option quotPrecheck false
local notation "W" => Sample205 ν R
local notation "L" => comap (fun u : W => u.ε) (𝓝 0)
local notation "dₛ" => fun u : W => @depth205 u.n u.M
local notation "K" => fun u : W => physicalHartree u.n u.M u.p zero_le_one u.a u.s
local notation "H" => fun u : W => barePeriodic ν u.n u.M
local notation "U" => fun u : W => hartreeEnergyRoot u.n u.M u.p zero_le_one u.a u.s
local notation "V" => fun u : W => bareRoot ν u.n u.M

open scoped MatrixOrder

theorem stiffness205 : Approx205 L dₛ dₛ K H := by
  constructor
  · refine ⟨forwardCost ν 1^2+4,by positivity,Eventually.of_forall fun u => ?_⟩
    exact ⟨stiff_norm205 (physical_Hartree_posDef u.p zero_le_one u.a u.s)
      (open_spectrum205 u.p u.a u.s),
      stiff_norm205 (bare_periodic_positive u.p) (bare_spectrum205 u.p)⟩
  intro δ hd
  have v : Tendsto (fun u : W => u.ε) L (𝓝 0) := tendsto_comap
  have q := (v.const_mul 3).mul_const (1/ν^2)
  rw [mul_zero,zero_mul] at q
  exact ⟨1,(q.eventually_lt_const hd).mono fun u e =>
    ⟨_,_,bare_match205 ν,(shift205 u.p u.a u.s).trans e.le,by simpa using hd.le⟩⟩

theorem function205 {f : ℝ → ℝ} (hf : ContinuousOn f (interval205 ν)) :
    Approx205 L dₛ dₛ (fun u => cfc f (K u)) (fun u => cfc f (H u)) := by
  apply approx_limit205
  intro δ hd
  obtain ⟨T,q⟩ := polynomial205 hf hd
  refine ⟨_,_,stiffness205.poly T,Eventually.of_forall fun u => ?_⟩
  exact ⟨q _ _ _ (physical_Hartree_posDef u.p zero_le_one u.a u.s)
      (open_spectrum205 u.p u.a u.s),
    q _ _ _ (bare_periodic_positive u.p) (bare_spectrum205 u.p)⟩

theorem forward205 : Approx205 L dₛ dₛ U V := by
  have v := function205 (R:=R) (ν:=ν) Real.continuous_sqrt.continuousOn
  have a (u : W) : U u=cfc Real.sqrt (K u) :=
    root205 (physical_Hartree_posDef u.p zero_le_one u.a u.s)
  have b (u : W) : V u=cfc Real.sqrt (H u) := root205 (bare_periodic_positive u.p)
  rwa [funext a,funext b]

include p in
theorem backward205 : Approx205 L dₛ dₛ (fun u => (U u)⁻¹) (fun u => (V u)⁻¹) := by
  have f : ContinuousOn (fun x => (Real.sqrt x)⁻¹) (interval205 ν) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun _ hx =>
      (Real.sqrt_pos_of_pos ((sq_pos_of_pos p).trans_le hx.1)).ne'
  have a (u : W) : (U u)⁻¹=cfc (fun x => (Real.sqrt x)⁻¹) (K u) :=
    inverse205 p (physical_Hartree_posDef u.p zero_le_one u.a u.s) (open_spectrum205 u.p u.a u.s)
  have b (u : W) : (V u)⁻¹=cfc (fun x => (Real.sqrt x)⁻¹) (H u) :=
    inverse205 p (bare_periodic_positive u.p) (bare_spectrum205 u.p)
  simp only [a,b]
  exact function205 f

end
end SlabHeat3D.EulerSum
