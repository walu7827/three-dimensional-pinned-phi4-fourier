import SlabHeat3D.M4Graded
import SlabHeat3D.GradeAdjoint

/-!
# M4: only the neighbouring grades meet a test grade

propagator.tex, le:graded: "Because the generator and its adjoint `L^*=ΘLΘ`
raise degree by at most two …, `LO_j` has components only in true degrees
`j+2`, `j` and `j-2`." Read from the test side: paired with a grade `O_jH` of
degree `2l`, `𝒦y` only sees the grades `2l-2`, `2l`, `2l+2` of `y`
(`pair_three`).
-/

namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "H" => Lp ℝ 2 (gibbs n M ν g ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε
local notation "GR" => grV (n:=n) (M:=M) hν hg hε
local notation "v" => realTrial hν hg hε
local notation "KP" => gibbsK (n:=n) (M:=M) hν hg hε

theorem gibbsK_rep (D : ℕ) {p : Ph → ℝ} (hp : Pol D p) (z : PS D) (hz : (z : H)=v hp.temperate) :
    (KP D z : H)=v (physical_transitK_degree ν g ε hp).temperate := by
  have : z=⟨(physical_trial_L2 hν hg hε hp.temperate).toLp p,⟨⟨p,hp⟩,rfl⟩⟩ := Subtype.ext hz
  subst this
  exact gibbsK_apply hν hg hε hp

theorem grade_poly (m : ℕ) (l : Fin (m+2)) (y : PS (2*(m+1))) :
    ∃ p : Ph → ℝ,∃ hp : Pol (2*(l:ℕ)) p,v hp.temperate=((GR m l y : PS (2*(m+1))) : H) := by
  have h := chainP_mem_succ (degChain hν hg hε (2*(m+1))) (degChain_mono hν hg hε _) l y
  unfold degChain at h
  simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel] at h
  obtain ⟨⟨p,hp⟩,e⟩ := h
  exact ⟨p,hp,e⟩

theorem transit_smul {d d' : ℕ} {p : Ph → ℝ} (hp : Pol d p) (hp' : Pol d' p) :
    v (physical_transitK_degree ν g ε hp).temperate=(-(n:ℝ)) • v (physical_generator_degree ν g ε 0 hp').temperate := by
  apply Lp.ext
  filter_upwards [(physical_trial_L2 hν hg hε (physical_transitK_degree ν g ε hp).temperate).coeFn_toLp,
    Lp.coeFn_smul (-(n:ℝ)) (v (physical_generator_degree ν g ε 0 hp').temperate),
    (physical_trial_L2 hν hg hε (physical_generator_degree ν g ε 0 hp').temperate).coeFn_toLp] with x a b c
  rw [b,Pi.smul_apply]
  change _=_ at a c
  unfold realTrial
  rw [a,c,smul_eq_mul]; rfl

/-- `𝒦` on a grade of `y`, through a polynomial representative. -/
theorem kp_grade (m : ℕ) (l : Fin (m+2)) (y : PS (2*(m+1))) {d : ℕ} {p : Ph → ℝ} (hp : Pol d p)
    (e : v hp.temperate=((GR m l y : PS (2*(m+1))) : H)) :
    (KP (2*(m+1)) (GR m l y) : H)=(-(n:ℝ)) • v (physical_trial_generator_temperate ν g ε 0 hp.temperate) := by
  obtain ⟨q,hq,eq⟩ := grade_poly hν hg hε m l y
  have hq' : Pol (2*(m+1)) q := pad_same_parity hq (by omega) (by omega)
  have e' : v hq'.temperate=((GR m l y : PS (2*(m+1))) : H) := eq
  have pq : q=p := real_trial_faithful hν hg hε hq'.temperate hp.temperate (e'.trans e.symm)
  subst pq
  rw [gibbsK_rep hν hg hε _ hq' _ e'.symm,transit_smul hν hg hε hq' hq']

include hν hg hε in
/-- Grades two or more below the test grade do not meet it. -/
theorem pair_low (m : ℕ) (l l' : Fin (m+2)) (hl : (l':ℕ)+2 ≤ l) (y : PS (2*(m+1)))
    {w : H} (hw : w ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*((l:ℕ)-1))) :
    ⟪w,(KP (2*(m+1)) (GR m l' y) : H)⟫_ℝ=0 := by
  obtain ⟨p,hp,e⟩ := grade_poly hν hg hε m l' y
  have hp' : Pol (2*(m+1)) p := pad_same_parity hp (by omega) (by omega)
  have e' : v hp'.temperate=((GR m l' y : PS (2*(m+1))) : H) := e
  rw [gibbsK_rep hν hg hε _ hp' _ e'.symm]
  have hk : Pol (2*((l:ℕ)-1)) (transitK ν g ε p) :=
    pad_same_parity (physical_transitK_degree ν g ε hp) (by omega) (by omega)
  have := hw.2 _ (real_trial_mem hν hg hε hk)
  rw [real_inner_comm]
  exact this

include hν hg hε in
/-- Grades two or more above the test grade do not meet it (no deep return). -/
theorem pair_high (hn : 0<n) (m : ℕ) (l l' : Fin (m+2)) (h1 : 1 ≤ (l:ℕ)) (hl : (l:ℕ)+2 ≤ l')
    (y : PS (2*(m+1))) {w : H} (hw : w ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*((l:ℕ)-1))) :
    ⟪w,(KP (2*(m+1)) (GR m l' y) : H)⟫_ℝ=0 := by
  obtain ⟨p,hp,e⟩ := grade_poly hν hg hε m l' y
  have hp' : Pol (2*(m+1)) p := pad_same_parity hp (by omega) (by omega)
  have e' : v hp'.temperate=((GR m l' y : PS (2*(m+1))) : H) := e
  rw [gibbsK_rep hν hg hε _ hp' _ e'.symm]
  have hp4 : Pol ((2*(l':ℕ)-4)+4) p := by rw [show 2*(l':ℕ)-4+4=2*(l':ℕ) by omega]; exact hp
  have mq : v hp4.temperate ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*(l':ℕ)-4+2) := by
    have := grV_next hν hg hε m l' (by omega) y
    rw [show 2*(l':ℕ)-4+2=2*((l':ℕ)-1) by omega]
    change v hp.temperate ∈ _
    rw [e]; exact this
  have o := generator_no_deep_return hν hg hε hn hp4 mq
  have wm : w ∈ PS (2*(l':ℕ)-4) := by
    have := hw.1
    exact (show PS (2*((l:ℕ)-1)+2) ≤ PS (2*(l':ℕ)-4) by
      rw [show 2*((l:ℕ)-1)+2=2*(l:ℕ) by omega,show 2*(l':ℕ)-4=2*((l':ℕ)-2) by omega]
      exact polySpace_mono hν hg hε (by omega)) this
  have t := transit_smul hν hg hε hp hp4
  rw [t,inner_smul_right,o w wm,mul_zero]

include hν hg hε in
/-- **Only the neighbouring grades meet a test grade.** -/
theorem pair_three (hn : 0<n) (m : ℕ) (l : Fin (m+2)) (h1 : 2 ≤ (l:ℕ)) (hm : (l:ℕ)+1 ≤ m+1)
    (y : PS (2*(m+1))) {w : H} (hw : w ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε (2*((l:ℕ)-1))) :
    ⟪w,(KP (2*(m+1)) y : H)⟫_ℝ=⟪w,(KP (2*(m+1)) (GR m ⟨l-1,by omega⟩ y) : H)⟫_ℝ+
      ⟪w,(KP (2*(m+1)) (GR m l y) : H)⟫_ℝ+⟪w,(KP (2*(m+1)) (GR m ⟨l+1,by omega⟩ y) : H)⟫_ℝ := by
  have ey : y=∑ i,GR m i y := by
    have := congrArg (fun T => T y) (grV_sum hν hg hε m)
    simpa using this.symm
  conv_lhs => rw [ey]
  rw [map_sum,Submodule.coe_sum,inner_sum]
  set lo : Fin (m+2) := ⟨l-1,by omega⟩
  set hi : Fin (m+2) := ⟨l+1,by omega⟩
  have d1 : lo ≠ l := fun e => by have := congrArg Fin.val e; simp [lo] at this <;> omega
  have d2 : lo ≠ hi := fun e => by have := congrArg Fin.val e; simp [lo,hi] at this <;> omega
  have d3 : l ≠ hi := fun e => by have := congrArg Fin.val e; simp [hi] at this
  rw [← Finset.sum_subset (subset_univ {lo,l,hi})]
  · rw [sum_insert (by simp [d1,d2]),sum_insert (by simp [d3]),sum_singleton,add_assoc]
  · intro l' _ hl'
    simp only [mem_insert,mem_singleton,not_or] at hl'
    obtain ⟨a,b,c⟩ := hl'
    have a' : (l':ℕ) ≠ l-1 := fun e => a (Fin.ext e)
    have b' : (l':ℕ) ≠ l := fun e => b (Fin.ext e)
    have c' : (l':ℕ) ≠ l+1 := fun e => c (Fin.ext e)
    rcases Nat.lt_or_ge (l':ℕ) l with h|h
    · exact pair_low hν hg hε m l l' (by omega) y hw
    · exact pair_high hν hg hε hn m l l' (by omega) (by omega) y hw

end

end SlabHeat3D
