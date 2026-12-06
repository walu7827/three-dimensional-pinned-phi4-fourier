import SlabHeat3D.BareCollisionLeg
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

theorem bare_collision_slot_l2 (p : 0<ν) :
    ∃ C : ℝ,0≤C ∧ ∀ (f : SlabWave → ℂ) (u : MemLp f 2 waveLaw),
      ∃ w : MemLp (bareCollisionSlot ν f) 2 (regularResonance ν p : Measure FreeWaves),
        ‖w.toLp _‖≤C*‖u.toLp _‖ := by
  choose K q b using bare_weighted_leg_l2 p
  refine ⟨∑ i,K i,sum_nonneg (fun i _ => q i),?_⟩
  intro f u
  let μ := (regularResonance ν p : Measure FreeWaves)
  let a := fun i k => bareCollisionWeight ν i k*f (collisionWaves k i)
  have e (s : Finset (Fin 4)) :
      ∃ w : MemLp (fun k => ∑ i ∈ s,a i k) 2 μ,‖w.toLp _‖≤(∑ i ∈ s,K i)*‖u.toLp _‖ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty,zero_mul]
      exact ⟨memLp_const _,by rw [Lp.norm_toLp]; simp⟩
    | @insert i s hi ih =>
      obtain ⟨w,r⟩ := ih
      obtain ⟨v,t⟩ := b i f u
      simp only [sum_insert hi,add_mul]
      refine ⟨v.add w,?_⟩
      exact (congrArg norm (MemLp.toLp_add v w)).le.trans ((norm_add_le _ _).trans (add_le_add t r))
  exact e univ

theorem bare_collision_product (ν : ℝ) (h f : SlabWave → ℂ) (k : FreeWaves) :
    bareCollisionDensity ν h f k=bareCollisionSlot ν h k*bareCollisionSlot ν f k := by
  have e (g : SlabWave → ℂ) : bareCollisionSlot ν g k=collisionDifference ν g k/
      (∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)) := by
    rw [bareCollisionSlot,collisionDifference,Finset.sum_div]
    exact sum_congr rfl fun i _ => by rw [bareCollisionWeight]; ring
  rw [e,e,bareCollisionDensity,Finset.prod_pow,div_mul_div_comm,pow_two]

theorem bare_collision_form_eq (p : 0<ν) (h f : SlabWave → ℂ) :
    regularCollisionForm ν p h f=(9*(π:ℂ)/16)*
      ∫ k,bareCollisionSlot ν h k*bareCollisionSlot ν f k ∂(regularResonance ν p : Measure FreeWaves) := by
  simp_rw [←bare_collision_product]
  rfl

private theorem pair_bound {μ : Measure FreeWaves} {a b : FreeWaves → ℂ}
    (u : MemLp a 2 μ) (v : MemLp b 2 μ) :
    ‖∫ k,a k*b k ∂μ‖≤‖u.toLp _‖*‖v.toLp _‖ := by
  have e := norm_integral_le_of_norm_le (u.norm.integrable_mul v.norm)
    (Eventually.of_forall fun k => (norm_mul (a k) (b k)).le)
  have d : (∫ k,‖a k‖*‖b k‖ ∂μ)=
      inner ℝ (v.norm.toLp _) (u.norm.toLp _) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [u.norm.coeFn_toLp,v.norm.coeFn_toLp] with k r s
    rw [r,s]
    rfl
  apply e.trans
  change (∫ k,‖a k‖*‖b k‖ ∂μ)≤_
  rw [d]
  have z := real_inner_le_norm (v.norm.toLp _) (u.norm.toLp _)
  rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm,eLpNorm_norm] at z
  rw [mul_comm ‖u.toLp _‖]
  simpa only [Lp.norm_toLp] using z

theorem bare_form_bound (p : 0<ν) :
    ∃ C : ℝ,0≤C ∧ ∀ (h f : SlabWave → ℂ) (u : MemLp h 2 waveLaw) (v : MemLp f 2 waveLaw),
      ‖regularCollisionForm ν p h f‖≤C*‖u.toLp _‖*‖v.toLp _‖ := by
  obtain ⟨D,q,b⟩ := bare_collision_slot_l2 p
  refine ⟨‖9*(π:ℂ)/16‖*D^2,by positivity,?_⟩
  intro h f u v
  obtain ⟨a,r⟩ := b h u
  obtain ⟨c,s⟩ := b f v
  rw [bare_collision_form_eq,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((pair_bound a c).trans
    (mul_le_mul r s (norm_nonneg _) (by positivity))) (norm_nonneg _)).trans_eq ?_
  ring

end
end SlabHeat3D
