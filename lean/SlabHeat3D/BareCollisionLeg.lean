import SlabHeat3D.BareContinuousCollision
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

theorem bare_collision_leg (p : 0<ν) :
    ∃ D : ℝ,0≤D ∧ ∀ (i : Fin 4) (f : SlabWave → ℂ) (u : MemLp f 2 waveLaw),
      ∃ v : MemLp (fun k => f (collisionWaves k i)) 2 (regularResonance ν p : Measure FreeWaves),‖v.toLp _‖≤D*‖u.toLp _‖ := by
  obtain ⟨K,_,b⟩ := weak_resonance_marginals p
  let a := ENNReal.ofReal K
  refine ⟨(a^((1/2:ℝ≥0∞).toReal)).toReal,ENNReal.toReal_nonneg,?_⟩
  intro i f u
  have m := (collision_leg_cont i).measurable.aemeasurable (μ:=(regularResonance ν p : Measure FreeWaves))
  have d := b _ le_rfl _ (tendsto_regular_resonance p) i
  have s := u.smul_measure (c:=a) ENNReal.ofReal_ne_top
  have v := s.mono_measure d
  refine ⟨v.comp_of_map m,?_⟩
  rw [Lp.norm_toLp,Lp.norm_toLp]
  have e := ENNReal.toReal_mono s.eLpNorm_ne_top (eLpNorm_mono_measure (p:=2) f d)
  rw [eLpNorm_map_measure v.aestronglyMeasurable m,
    eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul,ENNReal.toReal_mul] at e
  exact e

def bareCollisionWeight (ν : ℝ) (i : Fin 4) (k : FreeWaves) :=
  (waveSign (collisionSigns i):ℂ)*bareFrequency ν (0,collisionWaves k i)/
    (∏ j,(bareFrequency ν (0,collisionWaves k j):ℂ))

def bareCollisionSlot (ν : ℝ) (f : SlabWave → ℂ) (k : FreeWaves) :=
  ∑ i,bareCollisionWeight ν i k*f (collisionWaves k i)

theorem bare_weight_cont (p : 0<ν) (i : Fin 4) : Continuous (bareCollisionWeight ν i) := by
  have c (j : Fin 4) : Continuous (fun k => (bareFrequency ν (0,collisionWaves k j):ℂ)) :=
    Complex.continuous_ofReal.comp ((dispersion_cont ν).comp (continuous_const.prodMk (collision_leg_cont j)))
  exact (continuous_const.mul (c i)).div (continuous_finset_prod _ (fun j _ => c j))
    (fun k => prod_ne_zero_iff.mpr fun j _ => Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne')

theorem bare_weighted_leg_l2 (p : 0<ν) (i : Fin 4) :
    ∃ C : ℝ,0≤C ∧ ∀ (f : SlabWave → ℂ) (u : MemLp f 2 waveLaw),
      ∃ w : MemLp (fun k => bareCollisionWeight ν i k*f (collisionWaves k i)) 2 (regularResonance ν p : Measure FreeWaves),
        ‖w.toLp _‖≤C*‖u.toLp _‖ := by
  obtain ⟨D,q,d⟩ := bare_collision_leg p
  obtain ⟨K,b⟩ := isCompact_univ.exists_bound_of_continuousOn (bare_weight_cont p i).continuousOn
  refine ⟨|K| *D,by positivity,?_⟩
  intro f u
  obtain ⟨v,h⟩ := d i f u
  have z (k) : ‖bareCollisionWeight ν i k*f (collisionWaves k i)‖≤|K| *‖f (collisionWaves k i)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((b k trivial).trans (le_abs_self K)) (norm_nonneg _)
  have w := (v.const_smul ((|K|:ℝ):ℂ)).of_le
    ((bare_weight_cont p i).aestronglyMeasurable.mul v.aestronglyMeasurable)
    (Eventually.of_forall fun k => by simpa only [Pi.mul_apply,Pi.smul_apply,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_abs] using z k)
  refine ⟨w,?_⟩
  have e : ‖w.toLp _‖≤‖(v.const_smul ((|K|:ℝ):ℂ)).toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [w.coeFn_toLp,(v.const_smul ((|K|:ℝ):ℂ)).coeFn_toLp] with k g a
    rw [g,a]
    simpa only [Pi.mul_apply,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_abs] using z k
  rw [MemLp.toLp_const_smul _ v,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_abs] at e
  rw [mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))

end
end SlabHeat3D
