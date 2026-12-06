import SlabHeat3D.PartitionEdges
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

def anchor (b : OtherBlock p) : ↥b.val.val :=
  ⟨(p.nonempty_of_mem_parts b.val.property).choose,
    (p.nonempty_of_mem_parts b.val.property).choose_spec⟩

abbrev Rest (b : OtherBlock p) := {i : ↥b.val.val // i≠anchor p b}

def numberLeg (b : OtherBlock p) : Option (Rest p b) ≃ ↥b.val.val :=
  Equiv.optionSubtypeNe (anchor p b)

def labelLeg (b : OtherBlock p) : Option (Rest p b) ↪ α :=
  (numberLeg p b).toEmbedding.trans (Function.Embedding.subtype _)

theorem label_image (b : OtherBlock p) : univ.map (labelLeg p b)=b.val.val := by
  ext i
  rw [mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (numberLeg p b j).property
  · intro hi
    obtain ⟨j,h⟩ := (numberLeg p b).surjective ⟨i,hi⟩
    exact ⟨j,mem_univ _,congrArg Subtype.val h⟩

variable (S : Type*)

private def pairSites (b : PairBlock p) : (↥b.val.val → S) ≃ S × S := by
  have h := pair_labels p b
  let i : ↥b.val.val := ⟨firstPair p b,by rw [h.2]; simp⟩
  let j : ↥b.val.val := ⟨lastPair p b,by rw [h.2]; simp⟩
  refine ⟨fun f => (f i,f j),fun z k => if k.val=firstPair p b then z.1 else z.2,?_,?_⟩
  · intro f
    funext k
    have t := k.property
    simp only [h.2,mem_insert,mem_singleton] at t
    change (if k.val=firstPair p b then f i else f j)=f k
    rcases t with e|e
    · rw [if_pos e,show k=i from Subtype.ext e]
    · rw [if_neg (fun u => h.1 (u.symm.trans e)),show k=j from Subtype.ext e]
  · intro z
    simp [i,j,h.1.symm]

private def optionSites (K : Type*) : (Option K → S) ≃ S × (K → S) where
  toFun f := (f none,fun k => f (some k))
  invFun z i := i.elim z.1 z.2
  left_inv f := by funext i; cases i <;> rfl
  right_inv z := rfl

/-- The exact change of summation indices. It separates the two sites
of each pair from the anchor and remaining sites of each larger block. -/
def groupSites : (α → S) ≃
    (PairBlock p → S × S) × (OtherBlock p → S) × (∀ b,Rest p b → S) :=
  let un : ↥(univ : Finset α) ≃ α := Equiv.subtypeUnivEquiv mem_univ
  let parts := (un.symm.trans p.equivSigmaParts).arrowCongr (Equiv.refl S)
  let curry := Equiv.piCurry (fun (b : p.parts) (_ : ↥b.val) => S)
  let split := Equiv.piEquivPiSubtypeProd (fun b : p.parts => b.val.card=2)
    (fun b => ↥b.val → S)
  let pair := Equiv.piCongrRight (pairSites p S)
  let rest := Equiv.piCongrRight (fun b =>
    (((numberLeg p b).symm).arrowCongr (Equiv.refl S)).trans (optionSites S _))
  let separate := Equiv.arrowProdEquivProdArrow (OtherBlock p) (fun _ => S) (fun b => Rest p b → S)
  parts.trans (curry.trans (split.trans (pair.prodCongr (rest.trans separate))))

variable {S}

theorem group_pair (z : α → S) (b : PairBlock p) :
    (groupSites p S z).1 b=(z (firstPair p b),z (lastPair p b)) := rfl

theorem group_other (z : α → S) (b : OtherBlock p) (i : Option (Rest p b)) :
    i.elim ((groupSites p S z).2.1 b) ((groupSites p S z).2.2 b)=z (labelLeg p b i) := by
  cases i <;> rfl

theorem product_over_blocks (f : Finset α → ℂ) :
    (∏ b ∈ p.parts,f b)=
      (∏ b : PairBlock p,f b.val.val)*∏ b : OtherBlock p,f b.val.val := by
  rw [←prod_coe_sort p.parts f]
  exact (Fintype.prod_subtype_mul_prod_subtype (fun b : p.parts => b.val.card=2)
    (fun b => f b.val)).symm

theorem product_over_legs (f : α → ℂ) :
    (∏ i,f i)=(∏ b : PairBlock p,f (firstPair p b)*f (lastPair p b))*
      ∏ i : BlockLeg p,f i.2.val := by
  have h := prod_biUnion (f:=f) (t:=id) p.supIndep.pairwiseDisjoint
  rw [p.biUnion_parts] at h
  refine h.trans ?_
  rw [product_over_blocks p (fun b => ∏ i ∈ id b,f i),Fintype.prod_sigma]
  congr 1
  · refine prod_congr rfl (fun b _ => ?_)
    rw [id_eq,(pair_labels p b).2,prod_pair (pair_labels p b).1]
  · exact prod_congr rfl (fun b _ => (prod_coe_sort b.val.val f).symm)

end
end SlabHeat3D.EulerSum
