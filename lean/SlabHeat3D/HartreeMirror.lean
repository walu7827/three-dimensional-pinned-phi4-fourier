import SlabHeat3D.HartreeCutoffCovariance
import SlabHeat3D.HartreeLayers
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ}
local notation "I" => Site n M

def mirrorSite : I ≃ I := Fin.revPerm.prodCongr (Equiv.refl _)
private def mirrorBond : SlabBond n M ≃ SlabBond n M :=
  (Fin.revPerm.prodCongr (Equiv.refl _)).sumCongr (mirrorSite.sumCongr mirrorSite)

theorem depth_mirror (i : I) : endDepth (mirrorSite i).1=endDepth i.1 := by
  change min i.1.rev.val (n-i.1.rev.val)=min i.1.val (n-i.1.val)
  rw [Fin.val_rev]
  have := i.1.isLt; omega

variable [NeZero M]
omit [NeZero M] in
private theorem incidence_mirror_product (e : SlabBond n M) (i j : I) :
    slabIncidence (mirrorBond e) (mirrorSite i)*slabIncidence (mirrorBond e) (mirrorSite j)=
      slabIncidence e i*slabIncidence e j := by
  classical
  have inject (s : I) (t : I) : (mirrorSite s=mirrorSite t) ↔ s=t := mirrorSite.injective.eq_iff
  rcases e with ⟨l,a⟩|e
  · have first : (slabBondEnds (mirrorBond (.inl (l,a)))).1=mirrorSite (slabBondEnds (.inl (l,a))).2 := by
      change (l.rev.castSucc,a)=(l.succ.rev,a); rw [Fin.rev_succ]
    have last : (slabBondEnds (mirrorBond (.inl (l,a)))).2=mirrorSite (slabBondEnds (.inl (l,a))).1 := by
      change (l.rev.succ,a)=(l.castSucc.rev,a); rw [Fin.rev_castSucc]
    simp only [slabIncidence,Pi.sub_apply,Pi.single_apply,first,last,inject]; ring
  · rcases e with e|e
    · have first : (slabBondEnds (mirrorBond (.inr (.inl e)))).1=mirrorSite (slabBondEnds (.inr (.inl e))).1 := rfl
      have last : (slabBondEnds (mirrorBond (.inr (.inl e)))).2=mirrorSite (slabBondEnds (.inr (.inl e))).2 := rfl
      simp only [slabIncidence,Pi.sub_apply,Pi.single_apply,first,last,inject]
    · have first : (slabBondEnds (mirrorBond (.inr (.inr e)))).1=mirrorSite (slabBondEnds (.inr (.inr e))).1 := rfl
      have last : (slabBondEnds (mirrorBond (.inr (.inr e)))).2=mirrorSite (slabBondEnds (.inr (.inr e))).2 := rfl
      simp only [slabIncidence,Pi.sub_apply,Pi.single_apply,first,last,inject]

theorem hartree_matrix_mirror (ν g ε : ℝ) (v : Field n M) :
    hartreeMatrix ν g ε (v ∘ mirrorSite)=(hartreeMatrix ν g ε v).submatrix mirrorSite mirrorSite := by
  classical
  ext i j
  have b := (mirrorBond (n:=n) (M:=M)).sum_comp (fun e => slabIncidence e (mirrorSite i)*slabIncidence e (mirrorSite j))
  simp only [incidence_mirror_product] at b
  simp only [hartreeMatrix,Matrix.add_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,b]
  congr 1; by_cases h : i=j <;> simp [diagonal,h]

theorem physical_hartree_mirror {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
    (i : I) : hartreeProfile n M hν hg hε hs (mirrorSite i)=hartreeProfile n M hν hg hε hs i := by
  let v := hartreeProfile n M hν hg hε hs
  obtain ⟨hp,hf,hu⟩ := physical_hartree_self_consistent (n:=n) (M:=M) hν hg hε hs
  have eq := hu (v ∘ mirrorSite) (fun j => (hp _).1.le) (fun j => by rw [hartree_matrix_mirror,inv_submatrix_equiv]; exact hf (mirrorSite j))
  exact congrFun eq i

theorem physical_cutoff_profile_mirror {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
    (R : ℕ) (c : ℝ) (i : I) :
    cutoffProfile R (hartreeProfile n M hν hg hε hs) c (mirrorSite i)=cutoffProfile R (hartreeProfile n M hν hg hε hs) c i := by
  simp only [cutoffProfile,depth_mirror,physical_hartree_mirror]

end
end SlabHeat3D
