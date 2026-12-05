import SlabHeat3D.BareOutputSymbol
import SlabHeat3D.BareTimeApprox
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
local notation "Field₀" => ℝ → PacketPoint → ℂ

def bareIntegralSymbol (ν L : ℝ) (f : Sym) (x : PacketPoint) : Matrix Bool Bool ℂ :=
  fun i j => ∫ t in Ioc 0 L,bareOutputSymbol ν f t x i j

theorem bare_time_cont {a : Field₀} (c : Continuous (Function.uncurry a)) (L : ℝ) :
    Continuous (fun x => ∫ t in Ioc 0 L,a t x) := by
  simp_rw [setIntegral_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=0) (b:=L))]
  exact continuous_parametric_integral_of_continuous (f:=fun x t => a t x)
    (c.comp continuous_swap) isCompact_Icc

theorem bare_integral_cont {ν : ℝ} (hν : 0<ν) (L : ℝ) {f : Sym}
    (hf : ∀ i j,Continuous (fun x => f x i j)) (i j : Bool) :
    Continuous (fun x => bareIntegralSymbol ν L f x i j) := by
  exact bare_time_cont (a:=fun t x => bareOutputSymbol ν f t x i j)
    (bare_output_approx hν L hf i j).exactCont L

/-- R9 (77), removal of the chart and propagation approximations at fixed
input order. Uniform in slow position, all three wave numbers and both slots. -/
theorem bare_integral_approx {ν L : ℝ} (hν : 0<ν) (p : 0≤L) {f : Sym}
    (hf : ∀ i j,Continuous (fun x => f x i j)) (r : ℝ) (rp : 0<r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ {ι : Type} [Fintype ι] {D Z : SpatialPolynomial}
      {X : ι → SpatialPolynomial} {w : ι → ℝ → ℝ},ShiftRule ν L δ D Z X w →
      ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ i j,
        ‖bareIntegralSymbol ν L f x i j-shiftIntegralSymbol L D Z X w f x i j‖<r := by
  have h := eventually_all.mpr (fun i => eventually_all.mpr fun j =>
    bare_time_approx p (bare_output_approx hν L hf i j) r rp)
  filter_upwards [h] with δ u
  intro ι fi D Z X w rule x hx i j
  exact u i j rule x hx

theorem shift_products_reverse (p r y : PacketPoint → Bool → ℂ) (x : PacketPoint) (i j : Bool) :
    shiftProducts p r y (reverseWave x) j i=shiftProducts p r y x i j := by
  have e : reverseWave (reverseWave x)=x := by simp [reverseWave]
  simp only [shiftProducts,shiftSymmetric,e]
  ring

theorem bare_output_reverse (ν : ℝ) (f : Sym) (t : ℝ) (x : PacketPoint) (i j : Bool) :
    bareOutputSymbol ν f t (reverseWave x) j i=bareOutputSymbol ν f t x i j :=
  shift_products_reverse _ _ _ x i j

theorem bare_integral_reverse (ν L : ℝ) (f : Sym) (x : PacketPoint) (i j : Bool) :
    bareIntegralSymbol ν L f (reverseWave x) j i=bareIntegralSymbol ν L f x i j := by
  simp only [bareIntegralSymbol,bare_output_reverse]

theorem shift_integral_reverse {ι : Type} [Fintype ι] (L : ℝ) (D Z : SpatialPolynomial)
    (X : ι → SpatialPolynomial) (w : ι → ℝ → ℝ) (f : Sym) (x : PacketPoint) (i j : Bool) :
    shiftIntegralSymbol L D Z X w f (reverseWave x) j i=shiftIntegralSymbol L D Z X w f x i j := by
  simp only [shiftIntegralSymbol,shiftOutputSymbol,shift_products_reverse]

end
end SlabHeat3D
