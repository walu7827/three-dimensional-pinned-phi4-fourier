import SlabHeat3D.Cross198Split
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (p : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p hg he hs
local notation "ρ" => referenceGibbs U
local notation "Y" => fun (a : J) (x : Ph) => energyChart U x a

/-- Both sides of the marked block leave three labels in (198). -/
abbrev Pick198 (r : ℕ) := ↥(powersetCard r (univ : Finset (Fin (r+3))))

variable {r : ℕ}
theorem picked198 (s : Pick198 r) : s.val.card=r := (mem_powersetCard.mp s.property).2
theorem rest198 (s : Pick198 r) : s.valᶜ.card=3 := by
  rw [card_compl,Fintype.card_fin,picked198]
  omega

def layout198 (s : Pick198 r) : Fin r ⊕ Fin 3 ≃ Fin (r+3) :=
  let a := (s.val.orderIsoOfFin (picked198 s)).toEquiv
  let b := (s.valᶜ.orderIsoOfFin (rest198 s)).toEquiv
  let e : ↥(s.valᶜ) ≃ {i // i ∉ s.val} := Equiv.subtypeEquivRight (fun _ => mem_compl)
  (a.sumCongr (b.trans e)).trans (Equiv.sumCompl (· ∈ s.val))

def remain198 (s : Pick198 r) : Fin 3 ↪ Fin (r+3) :=
  (s.valᶜ.orderEmbOfFin (rest198 s)).toEmbedding

theorem outside_appell198 (s : Pick198 r) (a : Fin (r+3) → J) (x : Ph) :
    energyAppell U ρ (a ∘ outsideLegs s.val) x=energyAppell U ρ (a ∘ remain198 s) x := by
  letI := harmonic_probability (n:=n) (M:=M) p hg he hs
  have e := appell_map ρ (Y ∘ a) (outsideLegs s.val) univ x
  have b := appell_map ρ (Y ∘ a) (remain198 s) univ x
  rw [outside_legs_map] at e
  rw [show univ.map (remain198 s)=s.valᶜ from map_orderEmbOfFin_univ _ _] at b
  exact e.symm.trans b

def fill198 {E : Type*} (t : Pick198 3) (u d : Fin 3 → E) : Fin 6 → E :=
  Sum.elim u d ∘ (layout198 t).symm

theorem sum_fill198 {E : Type*} [Fintype E] (t : Pick198 3) (f : (Fin 6 → E) → ℂ) :
    (∑ a,f a)=∑ u,∑ d,f (fill198 t u d) := by
  let e := (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) E).symm.trans
    ((layout198 t).arrowCongr (Equiv.refl E))
  rw [←e.sum_comp,Fintype.sum_prod_type]
  rfl

theorem fill_rest198 {E : Type*} (t : Pick198 3) (u d : Fin 3 → E) :
    fill198 t u d ∘ remain198 t=d := by
  funext j
  change Sum.elim u d ((layout198 t).symm (layout198 t (.inr j)))=_
  rw [Equiv.symm_apply_apply]
  rfl

omit [NeZero M] in
theorem product198 (s : Pick198 r) (B : Matrix I I ℝ) (i : I) (a : Fin (r+3) → J) :
    siteProduct B i a s.val=∏ h,energyPositionRow B i (a (layout198 s (.inl h))) := by
  unfold siteProduct
  conv_lhs => rw [←map_orderEmbOfFin_univ s.val (picked198 s),prod_map]
  refine prod_congr rfl fun h _ => ?_
  change chartEntry B (.inl i) (a (layout198 s (.inl h)))=_
  cases a (layout198 s (.inl h)) <;> rfl

end
end SlabHeat3D.EulerSum
