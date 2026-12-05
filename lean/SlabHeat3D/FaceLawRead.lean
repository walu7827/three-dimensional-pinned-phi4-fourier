import SlabHeat3D.FaceHarmonicMoment
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "Q" => (fun x : Ph => (sigma (Prod.snd x):ℂ))

private def sameRead (m r : Measure Ph) (f : Ph → ℂ) : Prop :=
  Integrable f m ∧ Integrable f r ∧ (∫ x,f x ∂m)=∫ x,f x ∂r

omit [NeZero M] in
private theorem sum_read {m r : Measure Ph} {ι : Type*} [Fintype ι] {f : ι → Ph → ℂ}
    (e : ∀ i,sameRead m r (f i)) : sameRead m r (fun x => ∑ i,f i x) := by
  have a := fun i (_ : i ∈ Finset.univ) => (e i).1
  have b := fun i (_ : i ∈ Finset.univ) => (e i).2.1
  refine ⟨integrable_finset_sum _ a,integrable_finset_sum _ b,?_⟩
  rw [integral_finset_sum _ a,integral_finset_sum _ b]
  exact sum_congr rfl fun i _ => (e i).2.2

omit [NeZero M] in
private theorem mul_read {m r : Measure Ph} {f : Ph → ℂ} (z : ℂ) (e : sameRead m r f) :
    sameRead m r (fun x => z*f x) :=
  ⟨e.1.const_mul _,e.2.1.const_mul _,by rw [integral_const_mul,integral_const_mul,e.2.2]⟩

/-- R13 after (112). The two quadratic source reads agree even though
the position laws differ. -/
theorem face_law_read (A : Quad) :
    (∫ x,Q x*wickTwo A (energyChart W x) ∂ρ)=
      ∫ x,Q x*wickTwo A (energyChart W x) ∂G := by
  let f := fun (o : BathPort M) (a b : J) (x : Ph) =>
    (x.2 (heatSite o)^2-1)*centeredEntry W a b x
  have v (o a b) : sameRead ρ G (fun x => (f o a b x:ℂ)) := by
    have t : TG (centeredEntry W a b) := ((energyLeg W a).hasTemperateGrowth.mul
      (energyLeg W b).hasTemperateGrowth).sub (Function.HasTemperateGrowth.const _)
    have u : TG (f o a b) := (((phase_momentum_temperate _).pow 2).sub
      (Function.HasTemperateGrowth.const 1)).mul t
    refine ⟨(harmonic_integrable hν unitSpring he hs u).ofReal,
      (physical_temperate_integrable hν unitSpring he u).1.ofReal,?_⟩
    rw [integral_complex_ofReal,integral_complex_ofReal]
    exact congrArg Complex.ofReal (face_same_entry hν he hs _ _ _)
  have r := mul_read (1/2:ℂ) (sum_read fun o => mul_read (bathParity o:ℂ)
    (mul_read (1/2:ℂ) (sum_read fun a => sum_read fun b => mul_read (A a b) (v o a b))))
  have e : (fun x => Q x*wickTwo A (energyChart W x))=
      fun x => (1/2:ℂ)*∑ o,(bathParity o:ℂ)*((1/2:ℂ)*∑ a,∑ b,A a b*(f o a b x:ℂ)) := by
    funext x
    have u := congrArg Complex.ofReal (parity_centered x.2)
    rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ofNat] at u
    change (sigma x.2:ℂ)*_=_
    rw [show (sigma x.2:ℂ)=(1/2:ℂ)*∑ o,(bathParity o:ℂ)*((x.2 (heatSite o)^2-1:ℝ):ℂ) by
      simp only [←Complex.ofReal_mul (bathParity _)]; rw [u]; ring]
    rw [mul_assoc,sum_mul]
    congr 1
    refine sum_congr rfl fun o _ => ?_
    rw [mul_assoc,wickTwo,mul_left_comm _ (1/2:ℂ)]
    simp only [f,centeredEntry,Complex.ofReal_mul,Complex.ofReal_sub,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero,mul_sum]
    simp only [mul_left_comm (A _ _)]
  exact e.symm ▸ r.2.2

end
end SlabHeat3D
