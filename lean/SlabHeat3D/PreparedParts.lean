import SlabHeat3D.GibbsMomentumParts
import SlabHeat3D.MomentumGrowth
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "R" => ThermalRecord n M T
local notation "Ω" => PreparedSample n M
variable {ν g ε : ℝ}

local notation "W" => WindowControl (n:=n) (M:=M) ν g ε T
local notation "μ₀" => preparedLaw n M ν g ε

def initialScore (b : I) (z : Ω) := z.1.2 b^2-1

theorem sample_product (b : I) {f k : Ω → ℝ}
    (a : ∀ w, ContDiff ℝ ∞ (fun x => f (x,w)))
    (c : ∀ w, ContDiff ℝ ∞ (fun x => k (x,w))) :
    sampleD b (fun z => f z*k z)=fun z => f z*sampleD b k z+k z*sampleD b f z :=
  funext fun z => momentum_product b (a z.2) (c z.2) z.1

theorem sample_add (b : I) {f k : Ω → ℝ}
    (a : ∀ w, ContDiff ℝ ∞ (fun x => f (x,w)))
    (c : ∀ w, ContDiff ℝ ∞ (fun x => k (x,w))) :
    sampleD b (fun z => f z+k z)=fun z => sampleD b f z+sampleD b k z := by
  funext z
  unfold sampleD momentumD
  exact DFunLike.congr_fun
    (((((a z.2).differentiable (by simp)) z.1).hasFDerivAt.add
      (((c z.2).differentiable (by simp)) z.1).hasFDerivAt).fderiv) (momentumDirection b)

theorem sample_square_second (b : I) {f : Ω → ℝ}
    (a : ∀ w, ContDiff ℝ ∞ (fun x => f (x,w))) :
    sampleD b (sampleD b (fun z => f z^2))=
      fun z => 2*((sampleD b f z)^2+f z*sampleD b (sampleD b f) z) := by
  have c (w) : ContDiff ℝ ∞ (fun x => sampleD b f (x,w)) := momentum_smoothD (a w) b
  have p (w) : ContDiff ℝ ∞ (fun x => f (x,w)*sampleD b f (x,w)) := (a w).mul (c w)
  rw [show (fun z => f z^2)=(fun z => f z*f z) from funext (fun _ => pow_two _),
    sample_product b a a,sample_add b p p,sample_product b a c]
  funext z
  ring

variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
include hν hg he

theorem score_control (b : I) : W (initialScore b) :=
  (initial_momentum_control hν hg he b).sq.sub (WindowControl.const 1)

theorem prepared_twice (b : I) {f : Ω → ℝ}
    (c : ∀ w, ContDiff ℝ ∞ (fun x => f (x,w)))
    (a : W f) (d : W (sampleD b f)) (dd : W (sampleD b (sampleD b f))) :
    (∫ z, sampleD b (sampleD b f) z ∂μ₀)=∫ z, initialScore b z*f z ∂μ₀ := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  have p : W (fun z => z.1.2 b) := initial_momentum_control hν hg he b
  have i := a.integrable hν hg he
  have j := d.integrable hν hg he
  have k := dd.integrable hν hg he
  have l := (p.mul a).integrable hν hg he
  have m := (p.mul d).integrable hν hg he
  have o := (p.mul (p.mul a)).integrable hν hg he
  have q := ((score_control hν hg he b).mul a).integrable hν hg he
  unfold preparedLaw at *
  rw [integral_prod_symm _ k,integral_prod_symm _ q]
  apply integral_congr_ae
  filter_upwards [i.prod_left_ae,j.prod_left_ae,k.prod_left_ae,l.prod_left_ae,m.prod_left_ae,
    o.prod_left_ae] with w wi wj wk wl wm wo
  exact gibbs_twice_integrable hν hg he b (c w) wi wj wk wl wm wo


end
end SlabHeat3D
