import SlabHeat3D.Inner148Harmonic
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Ph" => Phase n M
local notation "Four" => Fin 4 → J
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

local notation "Y" => fun (u : Four) i x => energyChart U x (u i)

theorem innerFour148_split (f r : Finset (Fin 4) → ℝ) (one : r ∅=1)
    (odd : ∀ b : Finset (Fin 4),Odd b.card → r b=0) :
    subsetProduct f r univ=f univ+
      (∑ b ∈ powersetCard 2 univ,f b*r (univ \ b))+f ∅*r univ := by
  let u := (Finset.univ : Finset (Fin 4))
  let g := fun b => f b*r (u \ b)
  have h (k : ℕ) (hk : k=1 ∨ k=3) : (∑ b ∈ powersetCard k u,g b)=0 := by
    apply sum_eq_zero
    intro b hb
    obtain ⟨sub,c⟩ := mem_powersetCard.mp hb
    have v : Odd (u \ b).card := by
      rw [card_sdiff_of_subset sub,show u.card=4 by simp [u],Nat.odd_iff]
      omega
    simp [g,odd _ v]
  have full : powersetCard 4 u={u} := by
    ext b
    rw [mem_powersetCard,Finset.mem_singleton]
    have c : u.card=4 := by simp [u]
    exact ⟨fun d => Finset.eq_of_subset_of_card_le d.1 (by omega),by rintro rfl; exact ⟨fun _ h => h,c⟩⟩
  change (∑ b ∈ u.powerset,g b)=_
  rw [sum_powerset,show u.card=4 by simp [u] ]
  simp only [sum_range_succ,sum_range_zero,full,h 1 (by decide),h 3 (by decide),
    powersetCard_zero,sum_singleton]
  simp only [g,u,sdiff_empty,sdiff_self,Finset.bot_eq_empty,one,mul_one]
  ring

def innerRatio148 (V : Root) (μ ρ : Measure Ph) (u : Four) :=
  let F := fun i x => energyChart V x (u i)
  momentRatio148 (labelMoment μ F) (labelMoment ρ F)

theorem innerRatio148_blocks (u : Four) :
    innerRatio148 U G H u ∅=1 ∧
    (∀ b,Odd (Finset.card b) → innerRatio148 U G H u b=0) ∧
    ∀ b : LegPair 4,(innerRatio148 U G H u (univ \ b.val):ℂ)=
      diff148 U G H (u (restLegs b 0)) (u (restLegs b 1)) := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  letI := harmonic_probability (n:=n) (M:=M) p zero_le_one a s
  let f := labelMoment G (Y u)
  let g := labelMoment H (Y u)
  have z : f ∅=1 := by simp [f,labelMoment]
  have w : g ∅=1 := by simp [g,labelMoment]
  have one := ratio148_unit z w
  have oddG (b : Finset (Fin 4)) (o : Odd b.card) : partitionCumulant f b=0 :=
    gibbs_linear_odd (fun i => energyLeg U (u i)) b o
  have gauss (b : Finset (Fin 4)) (v : b.Nonempty) (t : b.card≠2) : partitionCumulant g b=0 :=
    harmonic_nonpair_zero p zero_le_one a s (fun i => energyLeg U (u i)) b v t
  have odd (b : Finset (Fin 4)) (o : Odd b.card) : partitionCumulant (momentRatio148 f g) b=0 := by
    have q := Nat.odd_iff.mp o
    have v := card_pos.mp (show 0<b.card by omega)
    rw [ratio148_log z w v,oddG b o,gauss b v (by omega),sub_self]
  have pair (b : Finset (Fin 4)) (t : b.card=2) : momentRatio148 f g b=f b-g b := by
    rw [←pair_log_of_singleton_zero _ one (fun c h => odd c (by rw [h]; decide)) t,
      ratio148_log z w (card_pos.mp (by omega)),
      pair_log_of_singleton_zero f z (fun c h => oddG c (by rw [h]; decide)) t,
      pair_log_of_singleton_zero g w (fun c h => gauss c (card_pos.mp (by omega)) (by omega)) t]
  refine ⟨one,ratio148_odd one odd,?_⟩
  intro b
  let r : Fin 2 ↪ Fin 4 := restLegs b
  have t : Finset.univ \ b.val=univ.map r := (rest_legs_map b).symm
  have q : (Finset.univ \ b.val).card=2 := by rw [t,card_map,card_univ,Fintype.card_fin]
  change (momentRatio148 f g (univ \ b.val):ℂ)=diff148 U G H (u (r 0)) (u (r 1))
  rw [pair _ q,t]
  simp only [f,g,labelMoment,prod_map,Fin.prod_univ_two,diff148,Matrix.of_apply]

theorem innerLabel148_change (u : Four) (x : Ph) :
    energyAppell U H u x=energyAppell U G u x+
      (∑ b : LegPair 4,energyAppell U G (u ∘ readLeg b) x*
        innerRatio148 U G H u (univ \ b.val))+innerRatio148 U G H u univ := by
  letI := gibbs_probability (n:=n) (M:=M) p zero_le_one a
  let f := fun b => appellCoefficient G (Y u) b x
  have z : f ∅=1 := by
    have h := congrFun (appell_normalization G (Y u) x) ∅
    rw [subset_product_empty] at h
    simpa [labelMoment,labelProduct] using h
  obtain ⟨one,odd,_⟩ := innerRatio148_blocks p a s u
  have q := innerFour148_split f _ one odd
  rw [z,one_mul,←sum_attach (powersetCard 2 (univ : Finset (Fin 4))),attach_eq_univ] at q
  refine (congrFun (ratio148_change G H (Y u) x) univ).trans (q.trans ?_)
  refine congrArg (fun t => f univ+t+innerRatio148 U G H u univ) (sum_congr rfl fun b _ => ?_)
  have e := appell_map G (Y u) (b.val.orderEmbOfFin (leg_pair_card b)).toEmbedding univ x
  rw [map_orderEmbOfFin_univ] at e
  exact congrArg (fun t => t*innerRatio148 U G H u (univ \ b.val)) e

end
end SlabHeat3D.EulerSum
