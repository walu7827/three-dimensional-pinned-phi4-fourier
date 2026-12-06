import SlabHeat3D.ClockPair
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
local notation "R" => trueSource (n:=n) (M:=M) ν g ε
local notation "V" => slabVolume n M
local notation "P" => truePair (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

local notation "H" => Lp ℂ 2 G

def sourceVector (t : ℝ) : H :=
  ((true_source_l2 (M:=M) hν hg he hn t).ofReal (K:=ℂ)).toLp _

local notation "Y" => sourceVector (M:=M) hν hg he hn

def sourceFunctional (t : ℝ) : H →L[ℂ] ℂ :=
  (innerSL ℂ (Y t)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (momentumReverse_gibbs ν g ε)).toContinuousLinearMap

local notation "L" => sourceFunctional (M:=M) hν hg he hn

theorem source_vector_ae (t : ℝ) : (Y t : Phase n M → ℂ)=ᵐ[G] fun x => (R t x:ℂ) :=
  ((true_source_l2 hν hg he hn t).ofReal (K:=ℂ)).coeFn_toLp

theorem functional_pair (t : ℝ) (f : H) : L t f=P f t := by
  let p := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  change ⟪Y t,Lp.compMeasurePreserving _ p f⟫_ℂ=_
  rw [L2.inner_def,truePair]
  apply integral_congr_ae
  filter_upwards [source_vector_ae hν hg he hn t,Lp.coeFn_compMeasurePreserving f p] with x hx hy
  rw [hx,hy,RCLike.inner_apply,Complex.conj_ofReal,mul_comm]
  rfl

theorem functional_local_bound (t : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ∀ f : H, ‖L s f‖≤C*‖f‖ := by
  let T := (t+1).toNNReal
  obtain ⟨B,m,h⟩ := transition_source_envelope (M:=M) hν hg he hn T
  refine ⟨‖m.toLp B‖,?_⟩
  filter_upwards [eventually_lt_nhds (lt_add_one t)] with s hs f
  have a : ‖Y s‖≤‖m.toLp B‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [source_vector_ae hν hg he hn s,m.coeFn_toLp] with x hx hy
    rw [hx,hy,Complex.norm_real]
    have e : R s x=R (s.toNNReal:ℝ) x := by
      simp only [trueSource,equilibriumTransition,microPath,Real.toNNReal_coe]
    rw [e]
    exact (h _ ⟨s.toNNReal.coe_nonneg,show s.toNNReal≤T from Real.toNNReal_le_toNNReal hs.le⟩ x).trans
      (le_abs_self _)
  let p := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  change ‖⟪Y s,Lp.compMeasurePreserving _ p f⟫_ℂ‖≤_
  exact (norm_inner_le_norm ..).trans (mul_le_mul a (Lp.norm_compMeasurePreserving f p).le
    (norm_nonneg _) (norm_nonneg _))

theorem moving_pair_cont :
    Continuous (fun p : H × ℝ => P p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨C,h⟩ := functional_local_bound (M:=M) hν hg he hn p.2
  have a : Tendsto (fun q : H × ℝ => L q.2 (q.1-p.1)) (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun q => C*‖q.1-p.1‖) (𝓝 p) (𝓝 0) from by
      simpa using ((continuous_const (y:=C)).mul
        ((continuous_fst.sub (continuous_const (y:=p.1))).norm)).tendsto p)
    filter_upwards [(continuous_snd.tendsto p).eventually h] with q hq
    exact hq _
  have b := ((reversed_trace hν hg he hn (Lp.memLp p.1) 0).1.comp continuous_snd).tendsto p
  have k := a.add b
  simp only [map_sub,functional_pair,sub_add_cancel,zero_add,Function.comp_apply] at k
  exact k


end
end SlabHeat3D
