import SlabHeat3D.PermutedLegPair
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g

theorem perm_two_leg (A : Matrix I I ℝ) (p : Equiv.Perm (Fin k)) (s : LegPair k)
    (K : (Fin k → J) → ℂ) (a : Fin k → J) :
    twoLegAction A s K (slotPerm p a)=
      twoLegAction A (permLegPair p s) (K ∘ slotPerm p) a := by
  obtain ⟨q,hq⟩ := chosen_permutation p s
  unfold twoLegAction
  rw [←Equiv.sum_comp (slotPerm q)]
  apply sum_congr rfl; intro b _
  rw [perm_fill_pair p s q hq]
  suffices e : twoLegKernel A s (slotPerm p a) (slotPerm q b)=
      twoLegKernel A (permLegPair p s) a b by rw [e]; rfl
  apply sum_congr rfl; intro i _
  let w := fun x => chartEntry A (.inl i) x
  let t := permLegPair p s
  have h (f : Fin 2 → ℝ) : f (q 0)*f (q 1)=f 0*f 1 := by
    simpa only [Fin.prod_univ_two] using Equiv.prod_comp q f
  change (w (a (p _))*w (a (p _)))*(w (b (q 0))*w (b (q 1)))=_
  rw [←hq,←hq,h (fun j => w (b j))]
  exact congrArg (· * (w (b 0)*w (b 1)))
    (h (fun j => w (a (t.val.orderEmbOfFin (leg_pair_card t) j))))

theorem perm_drift_leg (W : Matrix I I ℝ) (p : Equiv.Perm (Fin (k+1)))
    (h : Fin (k+1)) {K : X → ℂ} (hk : ∀ q t,K (slotPerm q t)=K t) (a : X) :
    driftLeg W h K (slotPerm p a)=driftLeg W (p h) K a := by
  apply sum_congr rfl; intro r _
  have e : Function.update (slotPerm p a) h r=slotPerm p (Function.update a (p h) r) := by
    funext j
    change Function.update (slotPerm p a) h r j=Function.update a (p h) r (p j)
    by_cases eq : j=h
    · subst j; simp
    rw [Function.update_of_ne eq,Function.update_of_ne (p.injective.ne eq)]
    rfl
  rw [e,hk]; rfl

theorem diagonal_drift_symmetric (W A : Matrix I I ℝ) (ε : ℝ)
    {K : X → ℂ} (hk : ∀ q t,K (slotPerm q t)=K t)
    (p : Equiv.Perm (Fin (k+1))) (a : X) :
    diagonalDriftApprox W A ε K (slotPerm p a)=diagonalDriftApprox W A ε K a := by
  rw [diagonal_as_marked,diagonal_as_marked]
  conv_rhs => rw [←Equiv.sum_comp p]
  apply sum_congr rfl; intro h _
  rw [markedDrift,markedDrift,perm_drift_leg W p h hk,sum_filter,sum_filter]
  congr 2
  conv_rhs => rw [←Equiv.sum_comp (permLegPair p)]
  apply sum_congr rfl; intro s _
  simp only [perm_pair_mem,perm_two_leg,
    show driftLeg W h K ∘ slotPerm p=driftLeg W (p h) K from funext (perm_drift_leg W p h hk)]

end
end SlabHeat3D
