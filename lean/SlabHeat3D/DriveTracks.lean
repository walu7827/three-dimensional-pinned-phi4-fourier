import SlabHeat3D.DriveFourth
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "P" => LagPoint n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Λ" => lagFieldLaw (n := n) (M := M) hν hg he hs
local notation "C₀" => hartreeProfile n M hν hg he hs

def driveKernel (w : DriveSample n M) (a b c d : P) :=
  centeredFour (fun p : P => C₀ p.2) a b c d (driveField U w)

def driveTerm (v : PairIndex n M) (u : ℝ) (p : FourTimes) (w : DriveSample n M) :=
  pairedTerm U (driveKernel hν hg he hs w) v (u,p)

private theorem track_read_measurable {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω → P → ℝ) (hx : ∀ i : I, Measurable (fun z : ℝ × Ω => x z.2 (z.1,i)))
    (V : Matrix I I ℝ) (d : I → ℝ) (v : PairIndex n M) (u : ℝ) :
    Measurable (fun z : FourTimes × Ω => pairedTerm V
      (fun a b c e => centeredFour (fun p : P => d p.2) a b c e (x z.2)) v (u,z.1)) := by
  obtain ⟨i,k,j,l,o,q⟩ := v
  have m (a : I) (f : FourTimes → ℝ) (hf : Measurable f) :
      Measurable (fun z : FourTimes × Ω => x z.2 (f z.1,a)^2-d a) := by
    apply Measurable.sub _ measurable_const
    apply Measurable.pow_const
    exact (hx a).comp (show Measurable (fun z : FourTimes × Ω => (f z.1,z.2)) from
      (hf.comp measurable_fst).prodMk measurable_snd)
  simp only [pairedTerm,centeredFour]
  refine Measurable.mul ?_ (((m i Prod.fst measurable_fst).mul
    (m j (fun p => p.2.1) (by fun_prop))).mul
    (m k (fun p => p.2.2.1) (by fun_prop)) |>.mul
    (m l (fun p => p.2.2.2) (by fun_prop)))
  exact (chain_continuous V (i,k,j,l,o,q)).measurable.comp
    (show Measurable (fun z : FourTimes × Ω => (u,z.1)) from
      measurable_const.prodMk measurable_fst)

theorem drive_term_measurable (v : PairIndex n M) (u : ℝ) :
    Measurable (Function.uncurry (driveTerm hν hg he hs v u)) :=
  track_read_measurable (driveField U) (drive_joint_measurable U) U C₀ v u

theorem drive_term_moment (v : PairIndex n M) (u : ℝ) {p : FourTimes} (hp : p∈trackDomain u) :
    Integrable (driveTerm hν hg he hs v u p) (driveLaw n M) ∧
      (∫ w, driveTerm hν hg he hs v u p w ∂driveLaw n M)=
        pairedTerm U (fieldKernel hν hg he hs) v (u,p) := by
  obtain ⟨i,k,j,l,o,q⟩ := v
  obtain ⟨a,b,_,c,d,_⟩ := hp
  obtain ⟨m,e⟩ := drive_four hν hg he hs (p.1,i) (p.2.1,j) (p.2.2.1,k) (p.2.2.2,l)
    a.le (a.trans b).le c.le (c.trans d).le
  refine ⟨m.const_mul (chainWeight U (i,k,j,l,o,q) (u,p)),?_⟩
  simp only [driveTerm,pairedTerm,driveKernel,integral_const_mul,e]

theorem drive_term_integrable (v : PairIndex n M) (u : ℝ) :
    Integrable (Function.uncurry (driveTerm hν hg he hs v u))
      ((volume.restrict (trackDomain u)).prod (driveLaw n M)) := by
  have m := (drive_term_measurable hν hg he hs v u).stronglyMeasurable
  have a := ae_restrict_mem (μ:=volume) (track_measurable u)
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨a.mono fun p hp => (drive_term_moment hν hg he hs v u hp).1,?_⟩
  obtain ⟨i,k,j,l,o,q⟩ := v
  let D := 60*(C₀ i)^4+60*(C₀ j)^4+60*(C₀ k)^4+60*(C₀ l)^4
  have c : Continuous (fun p : FourTimes => ‖chainWeight U (i,k,j,l,o,q) (u,p)‖*D) :=
    ((chain_continuous U _).comp (continuous_const.prodMk continuous_id)).norm.mul continuous_const
  apply (show Integrable _ (volume.restrict (trackDomain u)) from track_integrable c u).mono'
    m.norm.integral_prod_right.aestronglyMeasurable
  filter_upwards [a] with p hp
  obtain ⟨r,s,_,t,b,_⟩ := hp
  have h := drive_abs_four hν hg he hs (p.1,i) (p.2.1,j) (p.2.2.1,k) (p.2.2.2,l)
    r.le (r.trans s).le t.le (t.trans b).le
  dsimp only [Function.uncurry,driveTerm,pairedTerm,driveKernel]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)


end
end SlabHeat3D
