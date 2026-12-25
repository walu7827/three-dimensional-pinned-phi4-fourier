import SlabHeat3D.StableHartree
import SlabHeat3D.HartreeMirror

/-!
# M4: the Hartree root is invariant under the reflections and the mirror

Needed for "`D_n` preserves the symmetry sector" (the paper works in the sector throughout). The
translations are `hroot_transl`. Here: the graph Laplacian `L^TL` is invariant under the coordinate
reflections (from `potential_reflSite`, by polarization), hence so are the Hartree matrix, its
self-consistent profile and the root (`hroot_refl`); the mirror uses `hartree_matrix_mirror`,
`physical_hartree_mirror` (`hroot_mirror`).
-/

namespace SlabHeat3D.EulerSum
open Matrix Finset
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

/-- The gradient sum of the potential is the quadratic form of `L^TL`. -/
theorem lap_form (q : Field n M) :
    (∑ i,∑ j,(slabIncidenceᵀ*slabIncidence : Matrix I I ℝ) i j*(q i*q j))=
      (∑ j : Fin n,∑ a : Face M,(q (j.succ,a)-q (j.castSucc,a))^2)+
        ∑ s : Site n M,((q (s.1,shiftY s.2)-q s)^2+(q (s.1,shiftZ s.2)-q s)^2) := by
  have e1 : (∑ i,∑ j,(slabIncidenceᵀ*slabIncidence : Matrix I I ℝ) i j*(q i*q j))=
      ∑ e : SlabBond n M,(slabIncidence *ᵥ q) e^2 := by
    have p (e : SlabBond n M) : ((slabIncidence : Matrix (SlabBond n M) I ℝ) *ᵥ q) e^2=
        ∑ i : I,∑ j : I,(slabIncidence : Matrix (SlabBond n M) I ℝ) e i*
          (slabIncidence : Matrix (SlabBond n M) I ℝ) e j*(q i*q j) := by
      rw [sq,mulVec,dotProduct,Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    symm
    simp only [p]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_apply,transpose_apply,Finset.sum_mul]
  rw [e1,Fintype.sum_sum_type,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  simp only [slab_incidence_apply,slabBondEnds]
  congr 1
  exact Fintype.sum_prod_type _

theorem quadForm_submatrix (A : Matrix I I ℝ) (σ : I ≃ I) (z : Field n M) :
    (∑ i,∑ j,A.submatrix σ σ i j*(z (σ i)*z (σ j)))=∑ i,∑ j,A i j*(z i*z j) := by
  simp only [submatrix_apply]
  rw [Equiv.sum_comp σ (fun i => ∑ j,A i (σ j)*(z i*z (σ j)))]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => A i j*(z i*z j))

/-- **The Laplacian is reflection invariant.** -/
theorem lap_refl (b : Bool) (i j : I) :
    (slabIncidenceᵀ*slabIncidence : Matrix I I ℝ) (reflSite b i) (reflSite b j)=
      (slabIncidenceᵀ*slabIncidence : Matrix I I ℝ) i j := by
  set A : Matrix I I ℝ := slabIncidenceᵀ*slabIncidence
  have hA : Aᵀ=A := by simp only [A,transpose_mul,transpose_transpose]
  have inv (q : Field n M) : (∑ i,∑ j,A i j*(q (reflSite b i)*q (reflSite b j)))=∑ i,∑ j,A i j*(q i*q j) := by
    have h := potential_reflSite 0 1 0 b q
    unfold potential at h
    have h1 := lap_form (fun s => q (reflSite b s))
    have h2 := lap_form q
    simp only at h1
    rw [h1,h2]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_div,zero_add,
      Finset.sum_const_zero] at h
    linarith
  have hB : (A.submatrix (reflSite b) (reflSite b))ᵀ=A.submatrix (reflSite b) (reflSite b) := by
    rw [transpose_submatrix,hA]
  have z := symmetric_quadratic_zero (C:=A.submatrix (reflSite b) (reflSite b)-A)
    (by rw [transpose_sub,hB,hA]) fun y => by
      obtain ⟨z,rfl⟩ : ∃ z : Field n M,y=fun s => z (reflSite b s) :=
        ⟨fun s => y ((reflSite b).symm s),funext fun s => by simp⟩
      simp only [sub_apply,sub_mul,Finset.sum_sub_distrib]
      rw [quadForm_submatrix,inv]; ring
  have := congrFun (congrFun z i) j
  simp only [sub_apply,submatrix_apply,zero_apply] at this
  linarith

theorem hartree_matrix_refl (ν g ε : ℝ) (v : Field n M) (b : Bool) :
    hartreeMatrix ν g ε (v ∘ reflSite b)=(hartreeMatrix ν g ε v).submatrix (reflSite b) (reflSite b) := by
  ext i j
  simp only [hartreeMatrix,add_apply,submatrix_apply,smul_apply,lap_refl]
  congr 1
  by_cases h : i=j
  · subst h; simp
  · have h' : reflSite b i ≠ reflSite b j := (reflSite b).injective.ne h
    simp [diagonal,h,h']

variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

theorem physical_hartree_refl (b : Bool) (i : I) :
    hartreeProfile n M one_pos zero_le_one hε hs (reflSite b i)=hartreeProfile n M one_pos zero_le_one hε hs i := by
  obtain ⟨hp,hf,hu⟩ := physical_hartree_self_consistent (n:=n) (M:=M) one_pos zero_le_one hε hs
  have eq := hu (hartreeProfile n M one_pos zero_le_one hε hs ∘ reflSite b) (fun j => (hp _).1.le)
    (fun j => by rw [hartree_matrix_refl,inv_submatrix_equiv]; exact hf (reflSite b j))
  exact congrFun eq i

theorem hartree_refl (b : Bool) (i j : I) :
    physicalHartree n M one_pos zero_le_one hε hs (reflSite b i) (reflSite b j)=
      physicalHartree n M one_pos zero_le_one hε hs i j := by
  have hv : hartreeProfile n M one_pos zero_le_one hε hs ∘ reflSite b=hartreeProfile n M one_pos zero_le_one hε hs :=
    funext fun k => physical_hartree_refl hε hs b k
  have h := hartree_matrix_refl 1 1 ε (hartreeProfile n M one_pos zero_le_one hε hs) b
  rw [hv] at h
  have := congrFun (congrFun h i) j
  simp only [submatrix_apply] at this
  exact this.symm

theorem hartree_mirror (i j : I) :
    physicalHartree n M one_pos zero_le_one hε hs (mirrorSite i) (mirrorSite j)=
      physicalHartree n M one_pos zero_le_one hε hs i j := by
  have hv : hartreeProfile n M one_pos zero_le_one hε hs ∘ mirrorSite=hartreeProfile n M one_pos zero_le_one hε hs :=
    funext fun k => physical_hartree_mirror one_pos zero_le_one hε hs k
  have h := hartree_matrix_mirror 1 1 ε (hartreeProfile n M one_pos zero_le_one hε hs)
  rw [hv] at h
  have := congrFun (congrFun h i) j
  simp only [submatrix_apply] at this
  exact this.symm

theorem hroot_refl (b : Bool) (i j : I) :
    hartreeEnergyRoot n M one_pos zero_le_one hε hs (reflSite b i) (reflSite b j)=
      hartreeEnergyRoot n M one_pos zero_le_one hε hs i j := by
  rw [hroot_cfc hε hs]; exact cfc_sqrt_perm _ (reflSite b) (hartree_refl hε hs b) i j

theorem hroot_mirror (i j : I) :
    hartreeEnergyRoot n M one_pos zero_le_one hε hs (mirrorSite i) (mirrorSite j)=
      hartreeEnergyRoot n M one_pos zero_le_one hε hs i j := by
  rw [hroot_cfc hε hs]; exact cfc_sqrt_perm _ mirrorSite (hartree_mirror hε hs) i j

end
end SlabHeat3D.EulerSum
