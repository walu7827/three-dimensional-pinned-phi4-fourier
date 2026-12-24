import SlabHeat3D.M4OneOldDesc
import SlabHeat3D.M4OldSigma

/-!
# M4: le:dir-return, second line, the old part for general reading columns

directional.tex, proof of le:dir-return: "the weights on read slots are expanded in physical rows
and summed with the offsets ... All additive errors of Lemma le:gr-identities therefore cost at most
an extra `C^j`". The descent of `S^{⊗}Y` reads `Y` with the rows `S^*a_i`; expanded in the physical
columns (`phys_expand`) and grouped by offsets these are the reading columns `rdCol(0,p,τ)` with a
position or momentum flag `p` and an injective site map `τ` (possibly undefined at the boundary).
Here the readings of the unweighted old part are stated for such columns. `newOld_read'` is
`newOld_read` with the offset cover required only at the sites where the column is defined.
-/

namespace SlabHeat3D.FiniteMin
open Finset

theorem sum_cover_at {ι Λ Δ : Type*} [Fintype Λ] [Fintype Δ] [DecidableEq Λ] (φ : Δ → ι → Option Λ)
    {i : ι} (hφ : ∀ l,∃! δ,φ δ i=some l) (F : Λ → ℝ) :
    ∑ l,F l=∑ δ,(φ δ i).elim 0 F := by
  classical
  have e : ∀ δ,(φ δ i).elim 0 F=∑ l,if φ δ i=some l then F l else 0 := by
    intro δ
    cases h : φ δ i with
    | none => simp
    | some l => simp [Option.elim]
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  obtain ⟨δ,hδ,hu⟩ := hφ l
  rw [sum_eq_single δ]
  · simp [hδ]
  · intro b _ hb; rw [if_neg (fun h => hb (hu b h))]
  · simp

end SlabHeat3D.FiniteMin

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

/-- `newOld_read` with the offset cover required only where the reading column is defined. -/
theorem newOld_read' {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    (h : Fin 2 → ℝ) (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (x : Ten J (d+1))
    {Δ : Type*} [Fintype Δ] (φ : Δ → I → Option I) (hφ : ∀ i,(τm 0 i).isSome → ∀ l,∃! δ,φ δ i=some l) (W : Δ → ℝ)
    (hW0 : ∀ δ,0 ≤ W δ)
    (hW : ∀ δ i l,φ δ i=some l → |energyPositionRow (U)⁻¹ l ⬝ᵥ rdCol hν hε hs h p τm 0 i| ≤ W δ) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs h p τm)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l x))‖ ≤
      ∑ δ,W δ*physRowConst ν*‖readML (riseOld m0) (riseOld_inj m0)
        (rdCol hν hε hs ![0,h 1] ![true,p 1] ![φ δ,τm 1]) x‖ := by
  set s := newOld σ k1 m0
  have hs2 := newOld_inj σ k1 m0
  set sJ := riseSlots σ
  have hsJ : Injective sJ := riseSlots_inj σ
  set c := rdCol hν hε hs h p τm
  set e : I → J → ℝ := fun l => energyPositionRow (U)⁻¹ l
  set z : I → Ten J (d+3) := fun l => riseTenL σ dd l x
  obtain ⟨k2,k3,hk⟩ := fin3_other k1
  set π := perm3 k1 k2 k3 hk
  rw [← insJ_perm sJ hsJ π,insJ_rev _ (perm_inj sJ hsJ π)]
  have e0 : (sJ ∘ π) 0=s 0 := by simp [π,s,newOld,sJ]
  rw [e0]
  have hu : ∀ k',k' ≠ k1 → sJ k' ∉ Set.range s := by
    rintro k' hk' ⟨k,hk''⟩
    fin_cases k
    · exact hk' (hsJ hk'').symm
    · exact rest_ne_slots σ m0 k' hk''
  have hu1 : (sJ ∘ π) 1 ∉ Set.range s := by simpa [π] using hu k2 hk.1.symm
  have hu2 : (sJ ∘ π) 2 ∉ Set.range s := by simpa [π] using hu k3 hk.2.1.symm
  set c'' := setColM c 0 fun _ => (Pi.single dd 1 : J → ℝ)
  set S : I → Ten J (d+3) →L[ℝ] Ten J (d+3) := fun l =>
    (legOp (colMat dd (e l)) ((sJ ∘ π) 1)).comp (legOp (colMat dd (e l)) ((sJ ∘ π) 2))
  have hP := physRowConst_nonneg ν
  have hasm := readM_assemble s hs2 dd c c'' _ (fun i l => e l ⬝ᵥ c 0 i) S z (fun l i K => by
      simp only [S,ContinuousLinearMap.comp_apply]
      rw [qReadM_legOp_rest s hs2 dd c'' i _ hu1,qReadM_legOp_rest s hs2 dd c'' i _ hu2])
    (fun i ρ => by
      rw [readM_sum]
      exact sum_congr rfl fun l _ => readM_insert s hs2 c dd (e l) 0 _ i ρ)
  have hS : ∀ l v,‖S l v‖ ≤ physRowConst ν*‖v‖ := by
    intro l v
    have h1 := norm_insert_le dd (e l) ((sJ ∘ π) 1) (legOp (colMat dd (e l)) ((sJ ∘ π) 2) v)
    have h2 := norm_insert_le dd (e l) ((sJ ∘ π) 2) v
    have hl := posRow_dot hν hε hs l
    have hsq : ‖S l v‖^2 ≤ (physRowConst ν*‖v‖)^2 := by
      simp only [S,ContinuousLinearMap.comp_apply]
      calc _ ≤ (e l ⬝ᵥ e l)*((e l ⬝ᵥ e l)*‖v‖^2) := h1.trans
              (mul_le_mul_of_nonneg_left h2 (dotProduct_self_star_nonneg _))
        _ ≤ physRowConst ν*(physRowConst ν*‖v‖^2) := by
              have := dotProduct_self_star_nonneg (e l)
              gcongr
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hsq
  have hm0 : ∀ v : J → ℝ,mflow (D) 0 v=v := fun v => by
    rw [show mflow (D) 0=ContinuousLinearMap.id ℝ _ by simp [mflow]; rfl]; rfl
  set g : Δ → I → ℝ := fun δ i => ‖qReadM (riseOld m0) (riseOld_inj m0) dd
    (rdCol hν hε hs ![0,h 1] ![true,p 1] ![φ δ,τm 1]) i x‖
  set f : I → I → Ten J (d+3) := fun l i => qReadM s hs2 dd c'' i (z l)
  have hfg : ∀ δ i l,φ δ i=some l → ‖f l i‖=g δ i := by
    intro δ i l hδ
    refine norm_qReadM_newOld σ x.ofLp dd k1 m0 c'' _ i l (by simp [c'',setColM]) ?_ ?_
    · simp only [rdCol,Matrix.cons_val_zero,hm0,offCol,hδ]
      exact momentum_unit _ l
    · simp [c'',setColM,rdCol,c]
  rw [← Real.sqrt_sq (norm_nonneg _),norm_readML_sq]
  rw [show (∑ l,legOp (colMat dd (e l)) (s 0) (legOp (colMat dd (e l)) ((sJ ∘ π) 1)
      (legOp (colMat dd (e l)) ((sJ ∘ π) 2) (z l))))=∑ l,legOp (colMat dd (e l)) (s 0) (S l (z l)) from rfl,hasm]
  have hmk := offset_minkowski (fun i => ‖∑ l,(e l ⬝ᵥ c 0 i) • S l (f l i)‖)
    (fun δ i => W δ*physRowConst ν*g δ i) (fun i => norm_nonneg _) (fun i => ?_)
    (fun δ i => by have := hW0 δ; positivity)
  · refine hmk.trans (le_of_eq (sum_congr rfl fun δ _ => ?_))
    rw [show (∑ i,(W δ*physRowConst ν*g δ i)^2)=(W δ*physRowConst ν)^2*∑ i,g δ i^2 by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by have := hW0 δ; positivity)]
    congr 1
    rw [sum_norm_qReadM,Real.sqrt_sq (norm_nonneg _)]
  · by_cases hsome : (τm 0 i).isSome
    swap
    · have h0 : c 0 i=0 := by
        simp only [c,rdCol,offCol]
        rw [Option.not_isSome_iff_eq_none.mp hsome]
        simp
      simp only [h0,dotProduct_zero,zero_smul,sum_const_zero,norm_zero]
      exact sum_nonneg fun δ _ => by have := hW0 δ; have := norm_nonneg (qReadM (riseOld m0) (riseOld_inj m0) dd
        (rdCol hν hε hs ![0,h 1] ![true,p 1] ![φ δ,τm 1]) i x); positivity
    calc ‖∑ l,(e l ⬝ᵥ c 0 i) • S l (f l i)‖ ≤ ∑ l,abs (e l ⬝ᵥ c 0 i)*(physRowConst ν*‖f l i‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hS l _) (abs_nonneg _)
      _ = ∑ δ,(φ δ i).elim 0 (fun l => abs (e l ⬝ᵥ c 0 i)*(physRowConst ν*‖f l i‖)) := sum_cover_at φ (hφ i hsome) _
      _ ≤ ∑ δ,W δ*physRowConst ν*g δ i := sum_le_sum fun δ _ => by
          cases hδ : φ δ i with
          | none => simp only [Option.elim]; have := hW0 δ; positivity
          | some l =>
            simp only [Option.elim]
            rw [hfg δ i l hδ]
            have h1 := hW δ i l hδ
            have h2 : 0 ≤ g δ i := norm_nonneg _
            calc abs (e l ⬝ᵥ c 0 i)*(physRowConst ν*g δ i) ≤ W δ*(physRowConst ν*g δ i) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = _ := by ring

/-- The offset cover through a site map: `φ_δ(i)=τ(i)+δ`. -/
def offThrough (τ : I → Option I) (δ : Off n M) (i : I) : Option I := (τ i).bind (offMap δ)

theorem offThrough_inj {τ : I → Option I} (hτ : OptInj τ) (δ : Off n M) : OptInj (offThrough τ δ) := by
  intro i i' l h1 h2
  simp only [offThrough] at h1 h2
  cases e1 : τ i with
  | none => rw [e1] at h1; simp at h1
  | some j =>
    cases e2 : τ i' with
    | none => rw [e2] at h2; simp at h2
    | some j' =>
      rw [e1] at h1; rw [e2] at h2
      simp only [Option.bind_some] at h1 h2
      have := offMap_inj δ j j' l h1 h2
      subst this
      exact hτ i i' j e1 e2

/-- **A new and an old leg at the time `t`, general reading columns** (`newOld_t` for a flag
`p` and a site map `τ`): locality is needed for both position and momentum columns. -/
theorem newOld_t_gen {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl)
    (hloc : ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (x : Ten J (d+1)) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => t) p τm)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l x))‖ ≤
      ∑ δ : Off n M,min (EulerSum.mixedCost44 ν C*markDecay t) (Cl*Real.exp (t*κ)*Real.exp (-μ*(offLen δ:ℝ)))*
        physRowConst ν*‖readML (riseOld m0) (riseOld_inj m0)
          (rdCol hν hε hs ![0,t] ![true,p 1] ![offThrough (τm 0) δ,τm 1]) x‖ := by
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  refine newOld_read' hν hε hs σ k1 m0 dd _ _ _ x (offThrough (τm 0)) (fun i hi l => ?_) _
    (fun δ => le_min (by have := mark_decay_pos ht; positivity) (by positivity)) (fun δ i l hδ => le_min ?_ ?_)
  · obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hi
    obtain ⟨δ,h1,h2⟩ := offMap_cover j l
    refine ⟨δ,?_,fun δ' h' => h2 δ' ?_⟩
    · simp only [offThrough,hj,Option.bind_some]; exact h1
    · simpa only [offThrough,hj,Option.bind_some] using h'
  · have h1 := newCol_entry hν hε hs hc le_rfl ht (by simpa using decay) (p 0) (τm 0) l i
    rw [newCol_zero] at h1
    simpa [rdCol] using h1
  · simp only [offThrough] at hδ
    cases hj : τm 0 i with
    | none => rw [hj] at hδ; simp at hδ
    | some j =>
      rw [hj,Option.bind_some] at hδ
      have hsym : slabDistance l j=offLen δ := by
        rw [← offMap_dist hδ]; unfold slabDistance; rw [slab_steps_symm]
      have := hloc (p 0) l j
      rw [hsym] at this
      have e : rdCol hν hε hs (fun _ => t) p τm 0 i=mflow (D) t (siteReadingRow (U)⁻¹ (p 0) j) := by
        simp only [rdCol,offCol,hj]
      rw [e]
      simpa [neg_mul] using this

/-- **With the previous level read** (`newOld_two` for general reading columns). -/
theorem newOld_two_gen {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ R : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hR : 0<R)
    (hloc : ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k))
    (x : Ten J (d+1)) {T A : ℝ} (hA : 0 ≤ A) (htT : t ≤ T) (hx : TwoRd hν hε hs x T A) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => t) p τm)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l x))‖ ≤
      physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*markDecay t*(Real.exp 1*(2*(1+R))^3)+
        Cl*Real.exp (t*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3) := by
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hm := (mark_decay_pos ht).le
  have hP := physRowConst_nonneg ν
  have hb := brk_nonneg n (le_refl (0:ℝ))
  refine (newOld_t_gen hν hε hs σ k1 m0 dd hc ht decay hCl hloc p τm x).trans ?_
  have hrd : ∀ δ : Off n M,‖readML (riseOld m0) (riseOld_inj m0)
      (rdCol hν hε hs ![0,t] ![true,p 1] ![offThrough (τm 0) δ,τm 1]) x‖ ≤ A*brk n 0 := by
    intro δ
    refine hx (riseOld m0) (riseOld_inj m0) 0 ![0,t] le_rfl (fun k => ?_) (fun k => ?_) _ _ (fun k => ?_)
    · fin_cases k <;> simp [ht]
    · fin_cases k <;> simp [htT,(ht.trans htT)]
    · fin_cases k
      · exact offThrough_inj (hτm 0) δ
      · exact hτm 1
  calc ∑ δ : Off n M,min (EulerSum.mixedCost44 ν C*markDecay t) (Cl*Real.exp (t*κ)*Real.exp (-μ*(offLen δ:ℝ)))*
        physRowConst ν*‖readML (riseOld m0) (riseOld_inj m0)
          (rdCol hν hε hs ![0,t] ![true,p 1] ![offThrough (τm 0) δ,τm 1]) x‖
      ≤ ∑ δ : Off n M,min (EulerSum.mixedCost44 ν C*markDecay t) (Cl*Real.exp (t*κ)*Real.exp (-μ*(offLen δ:ℝ)))*
          physRowConst ν*(A*brk n 0) := sum_le_sum fun δ _ => by
        have : 0 ≤ min (EulerSum.mixedCost44 ν C*markDecay t) (Cl*Real.exp (t*κ)*Real.exp (-μ*(offLen δ:ℝ))) :=
          le_min (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hrd δ) (by positivity)
    _ = physRowConst ν*(A*brk n 0)*∑ δ : Off n M,min (EulerSum.mixedCost44 ν C*markDecay t)
          ((Cl*Real.exp (t*κ))*Real.exp (-μ*(offLen δ:ℝ))) := by rw [mul_sum]; exact sum_congr rfl fun δ _ => by ring
    _ ≤ _ := by
        gcongr
        exact offset_cut hμ hR (by positivity) (by positivity)

/-- **The crude bound** of a read new leg (`newOld_crude` for general reading columns). -/
theorem newOld_crude_gen {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    {C t : ℝ} (hc : 0<C) (ht : 0 ≤ t)
    (decay : ∀ u ∈ Icc (0:ℝ) t,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k)) (x : Ten J (d+1)) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => t) p τm)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l x))‖ ≤
      √(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*‖x‖ := by
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hm := (mark_decay_pos ht).le
  have ecol : (fun (_ : Fin 3) l => energyPositionRow (U)⁻¹ l)=(fun (_ : Fin 3) l => newCol hν hε hs 0 l) := by
    funext k l; rw [newCol_zero]
  rw [ecol]
  have h1 := meet1_slab hν hε hs (newOld σ k1 m0) (newOld_inj σ k1 m0) (riseSlots σ) (riseSlots_inj σ) dd hc
    le_rfl (fun _ => t) ht (fun _ => le_rfl) (fun _ => by simpa using decay) p τm hτm
    (fun l => riseTenL σ dd l x) (k1:=k1) rfl
    (by rintro ⟨k,hk⟩; exact rest_ne_slots σ m0 k hk.symm)
  have hw : ∑ l,‖riseTenL σ dd l x‖^2 ≤ ‖x‖^2 := riseTen_norm x.ofLp σ dd
  rw [← norm_readML_sq] at h1
  have h2 : ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => t) p τm)
      (insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs 0 l) (fun l => riseTenL σ dd l x))‖^2 ≤
      (√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*‖x‖)^2 := by
    refine h1.trans ?_
    rw [zero_add]
    have hsq : (√(physRowConst ν^3)*(EulerSum.mixedCost44 ν C*markDecay t)*‖x‖)^2=
        physRowConst ν*physRowConst ν*(EulerSum.mixedCost44 ν C*markDecay t)^2*physRowConst ν*‖x‖^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring
    rw [hsq]
    gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h2

/-- **A descent through a new and an old leg** (`newOld_desc` for general reading columns). -/
theorem newOld_desc_gen {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (k1 : Fin 3) (m0 : Fin d) (dd : J)
    (hn : 0<n) {C N Ut R : ℝ} (hc : 0<C) (hU : 0 ≤ Ut) (hUN : Ut ≤ N) (hR : 0<R)
    (decay : ∀ u ∈ Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (hτm : ∀ k,OptInj (τm k))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Icc 0 N,|wt t| ≤ 1) {X : ℝ} (hX : ∀ t ∈ Icc 0 N,‖x t‖ ≤ X)
    {T A : ℝ} (hA : 0 ≤ A) (hUT : Ut ≤ T) (hTw : ∀ t ∈ Icc 0 Ut,TwoRd hν hε hs (x t) T A) :
    ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0) (rdCol hν hε hs (fun _ => 0) p τm)
        (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖ ≤
      physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut) := by
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hP := physRowConst_nonneg ν
  have hb0 := brk_nonneg n (le_refl (0:ℝ))
  set K := EulerSum.mixedCost44 ν C
  set c0 := rdCol hν hε hs (fun _ => 0) p τm
  set L := readML (newOld σ k1 m0) (newOld_inj σ k1 m0) c0
  set B := ∑ r ∈ outJ (riseSlots σ),legOp (D)ᵀ r
  set G : ℝ → I → Ten J (d+3) := fun t l => NormedSpace.exp (t • B) (riseTenL σ dd l (x t))
  have hG : ∀ l,Continuous fun t => G t l := fun l =>
    (exp_cont B).clm_apply ((riseTenL σ dd l).continuous.comp hx)
  have hexpI : ∀ t,NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))=
        insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l) (G t) := fun t =>
    exp_insJ _ (riseSlots_inj σ) _ t dd _ _
  set F : ℝ → Ten J (d+3) := fun t => wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  have hF : Continuous F := by
    have e : F=fun t => wt t • insJ (riseSlots σ) dd (fun _ l => newCol hν hε hs t l) (G t) :=
      funext fun t => by simp only [F,hexpI]
    rw [e]; exact hwt.smul (insJ_newCol_cont hν hε hs _ (riseSlots_inj σ) dd G hG)
  set Q : ℝ → ℝ := fun t => ‖readML (newOld σ k1 m0) (newOld_inj σ k1 m0)
      (rdCol hν hε hs (fun _ => t) p τm)
      (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))‖
  have hpt : ∀ t ∈ Icc 0 N,‖L (F t)‖ ≤ Q t := by
    intro t ht
    simp only [F]
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    have h1 := exp_read_shift hν hε hs (newOld σ k1 m0) (newOld_inj σ k1 m0) ht.1 (fun _ => 0) p
      τm dd (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
    simp only [add_zero] at h1
    calc abs (wt t)*‖L (NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
          (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t))))‖
        ≤ 1*Q t := mul_le_mul (hw1 t ht) h1 (norm_nonneg _) zero_le_one
      _ = Q t := one_mul _
  have piece : ∀ a b,0 ≤ a → a ≤ b → b ≤ N → ∀ g : ℝ → ℝ,ContinuousOn g (uIcc a b) →
      (∀ t ∈ Icc a b,Q t ≤ g t) → ‖L (∫ t in a..b,F t)‖ ≤ ∫ t in a..b,g t := by
    intro a b ha hab hbN g hg hle
    rw [← L.intervalIntegral_comp_comm (hF.intervalIntegrable a b)]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall fun t ht => ?_)
      hg.intervalIntegrable
    have ht' : t ∈ Icc a b := ⟨ht.1.le,ht.2⟩
    exact (hpt t ⟨ha.trans ht'.1,ht'.2.trans hbN⟩).trans (hle t ht')
  change ‖L (∫ t in (0)..N,F t)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=Ut) (hF.intervalIntegrable 0 Ut)
    (hF.intervalIntegrable Ut N),map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · set E1 := Real.exp 1*(2*(1+R))^3
    set S1 := Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3
    have hS1 : 0 ≤ S1 := by positivity
    have hE1 : 0 ≤ E1 := by positivity
    refine (piece 0 Ut le_rfl hU hUN (fun t => physRowConst ν*(A*brk n 0)*(K*markDecay t*E1+S1)) ?_
      (fun t ht => ?_)).trans ?_
    · exact continuousOn_const.mul (((continuousOn_const.mul (mark_cont_on le_rfl hU)).mul continuousOn_const).add
        continuousOn_const)
    · refine (newOld_two_gen hν hε hs σ k1 m0 dd hc ht.1 (fun u hu => decay u ⟨hu.1,hu.2.trans (ht.2.trans hUN)⟩)
        hCl hμ hR (hloc t ht.1) p τm hτm (x t) hA (ht.2.trans hUT) (hTw t ht)).trans ?_
      have hm := (mark_decay_pos ht.1).le
      have he : Real.exp (t*κ) ≤ Real.exp (Ut*κ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hκ)
      have h2 : Cl*Real.exp (t*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3 ≤ S1 := by simp only [S1]; gcongr
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)
    · have hint : ∫ t in (0)..Ut,markDecay t ≤ 13 := by
        have := mark_int_tail le_rfl hU
        simpa [EulerSum.delay193] using this
      have hmi : IntervalIntegrable markDecay MeasureTheory.volume 0 Ut := (mark_cont_on le_rfl hU).intervalIntegrable
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        ((hmi.const_mul K).mul_const E1) intervalIntegrable_const,intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
      gcongr
  · refine (piece Ut N hU hUN le_rfl (fun t => √(physRowConst ν^3)*K*X*markDecay t)
      (continuousOn_const.mul (mark_cont_on hU hUN)) (fun t ht => ?_)).trans ?_
    · have ht0 : 0 ≤ t := hU.trans ht.1
      have htN : t ∈ Icc 0 N := ⟨ht0,ht.2⟩
      refine (newOld_crude_gen hν hε hs σ k1 m0 dd hc ht0 (fun u hu => decay u ⟨hu.1,hu.2.trans ht.2⟩) p τm hτm (x t)).trans ?_
      have hm := (mark_decay_pos ht0).le
      calc √(physRowConst ν^3)*(K*markDecay t)*‖x t‖ ≤ √(physRowConst ν^3)*(K*markDecay t)*X := by
            gcongr; exact hX t htN
        _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul]
      have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hU.trans hUN⟩)
      gcongr
      exact mark_int_tail hU hUN


theorem rdCol_zero_gen (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I) (k : Fin 2) (i : I) :
    rdCol hν hε hs (fun _ => 0) p τm k i=offCol U (p k) (τm k) i := by
  simp only [rdCol]
  rw [show mflow (D) 0=ContinuousLinearMap.id ℝ _ by simp [mflow]; rfl]; rfl

theorem offCol_sq (p : Bool) (τ : I → Option I) (i : I) : ∑ x,offCol U p τ i x^2 ≤ physRowConst ν := by
  have := offCol_length hν hε hs p τ i
  simpa [dotProduct,sq] using this

/-- **Two old legs read** (`rc_old_two` for general reading columns). -/
theorem rc_old_two_gen (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (s2' : Fin 2 → Fin d) (hs2' : Injective s2')
    (e : Fin 2 → Fin 3) (he : Injective e) (k0 : Fin 3) (hk0 : ∀ k,e k ≠ k0)
    (hold : ∀ k,firstThree d (e k)=riseRest σ (s2' k))
    (dd : J) {C N : ℝ} (hc : 0<C) (hN : 0 ≤ N)
    (decay : ∀ u ∈ Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Icc 0 N,|wt t| ≤ 1) (pp : Fin 3 → Bool) (ττ : Fin 3 → I → Option I) :
    ∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i)
      (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))) q^2 ≤
      physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
        ∫ t in (0)..N,‖readML (prevSlots s2') (prevSlots_inj s2' hs2')
          (rdCol hν hε hs (fun k => t+0) (fun k => pp (e k)) (fun k => ττ (e k))) (x t)‖^2) := by
  set Y := ∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  have h3 := read3_le_two (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) k0 e he hk0
    (physRowConst_nonneg ν) (fun i => offCol_sq hν hε hs _ _ i) dd Y
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (physRowConst_nonneg ν))
  have es : firstThree d ∘ e=oldSlots σ s2' := funext hold
  have ec : (fun k : Fin 2 => (fun (k : Fin 3) (i : I) => offCol U (pp k) (ττ k) i) (e k))=
      rdCol hν hε hs (fun _ => 0) (fun k => pp (e k)) (fun k => ττ (e k)) := by
    funext k i; exact (rdCol_zero_gen hν hε hs (fun k => pp (e k)) (fun k => ττ (e k)) k i).symm
  rw [ec,norm_readML_congr es _ (oldSlots_inj σ s2' hs2')]
  exact two_old_slab hν hε hs hn σ s2' hs2' dd hc hN decay _ _ _ x hx wt hwt hw1


/-- **The return column of one rise term that is not newest** (`rc_old_sigma` for general reading columns). -/
theorem rc_old_sigma_gen (hn : 0<n) {d : ℕ} (σ : Equiv.Perm (Fin (d+3))) (hσ : EulerSum.hasOld197 σ) (dd : J)
    {C N Ut R B : ℝ} (hc : 0<C) (hU : 0 ≤ Ut) (hUN : Ut ≤ N) (hR : 0<R) (hNB : N ≤ n*B)
    (decay : ∀ u ∈ Icc (0:ℝ) N,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {Cl κ μ : ℝ} (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (x : ℝ → Ten J (d+1)) (hx : Continuous x) (wt : ℝ → ℝ) (hwt : Continuous wt)
    (hw1 : ∀ t ∈ Icc 0 N,|wt t| ≤ 1) {X : ℝ} (hX : ∀ t ∈ Icc 0 N,‖x t‖ ≤ X)
    {T A : ℝ} (hA : 0 ≤ A) (hNT : N ≤ T) (hTw : ∀ t ∈ Icc 0 N,TwoRd hν hε hs (x t) T A)
    (pp : Fin 3 → Bool) (ττ : Fin 3 → I → Option I) (hττ : ∀ k,OptInj (ττ k)) :
    √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i)
      (∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))) q^2) ≤
      √(physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
          (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)))))+
        √(physRowConst ν)*(physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut)) := by
  set Y := ∫ t in (0)..N,wt t • NormedSpace.exp (t • cSum (j:=d+3) (D)ᵀ)
        (insJ (riseSlots σ) dd (fun _ l => energyPositionRow (U)⁻¹ l) (fun l => riseTenL σ dd l (x t)))
  have hP := physRowConst_nonneg ν
  have hK := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hb0 := brk_nonneg n (le_refl (0:ℝ))
  have hN : 0 ≤ N := hU.trans hUN
  set NOB := physRowConst ν*(A*brk n 0)*(EulerSum.mixedCost44 ν C*13*(Real.exp 1*(2*(1+R))^3)+
          Ut*(Cl*Real.exp (Ut*κ)*Real.exp (-(μ*R/2))*(2*(1+2/μ))^3))+
        √(physRowConst ν^3)*EulerSum.mixedCost44 ν C*X*(13*EulerSum.delay193 Ut)
  set TWO := physRowConst ν*(2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C)*
          (A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10))))
  have hTWO : 0 ≤ √TWO := Real.sqrt_nonneg _
  have hNOB : 0 ≤ √(physRowConst ν)*NOB := by
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hN⟩)
    have := EulerSum.delay193_pos hU
    positivity
  obtain ⟨qo,hqo⟩ := has_old_slot σ hσ
  obtain ⟨mo,hmo⟩ := old_slot σ hqo
  by_cases hB : ∃ qn,qn ≠ qo ∧ firstThree d qn ∈ Set.range (riseSlots σ)
  · obtain ⟨qn,hne,k1,hk1⟩ := hB
    obtain ⟨q3,h1,h2⟩ := fin3_third' qn qo hne
    set e : Fin 2 → Fin 3 := ![qn,qo]
    have he : Injective e := vec2_inj hne
    have hk0 : ∀ k,e k ≠ q3 := fun k => by fin_cases k <;> simp [e,h1,h2]
    have h3 := read3_le_two (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) q3 e he hk0
      (physRowConst_nonneg ν) (fun i => offCol_sq hν hε hs _ _ i) dd Y
    have es : firstThree d ∘ e=newOld σ k1 mo := by
      funext k; fin_cases k
      · exact hk1.symm
      · exact hmo.symm
    have ec : (fun k : Fin 2 => (fun (k : Fin 3) (i : I) => offCol U (pp k) (ττ k) i) (e k))=
        rdCol hν hε hs (fun _ => 0) (fun k => pp (e k)) (fun k => ττ (e k)) := by
      funext k i; exact (rdCol_zero_gen hν hε hs (fun k => pp (e k)) (fun k => ττ (e k)) k i).symm
    rw [ec,norm_readML_congr es _ (newOld_inj σ k1 mo)] at h3
    have hd := newOld_desc_gen hν hε hs σ k1 mo dd hn hc hU hUN hR decay hCl hμ hκ hloc
      (fun k => pp (e k)) (fun k => ττ (e k)) (fun k => hττ (e k)) x hx wt hwt hw1 hX hA
      (hUN.trans hNT) (fun t ht => hTw t ⟨ht.1,ht.2.trans hUN⟩)
    have hsq : ∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) Y q^2 ≤
        (√(physRowConst ν)*NOB)^2 := by
      refine h3.trans ?_
      rw [mul_pow,Real.sq_sqrt hP]
      gcongr
    calc √(∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) Y q^2)
        ≤ √((√(physRowConst ν)*NOB)^2) := Real.sqrt_le_sqrt hsq
      _ = √(physRowConst ν)*NOB := Real.sqrt_sq hNOB
      _ ≤ _ := le_add_of_nonneg_left hTWO
  · push Not at hB
    obtain ⟨q1,q2,h01,h02,h12⟩ := fin3_other qo
    obtain ⟨m1,hm1⟩ := old_slot σ (hB q1 h01.symm)
    obtain ⟨m2,hm2⟩ := old_slot σ (hB q2 h02.symm)
    set s2' : Fin 2 → Fin d := ![m1,m2]
    have hs2' : Injective s2' := vec2_inj fun e12 => h12 (firstThree_inj d (hm1.symm.trans (e12 ▸ hm2)))
    set e : Fin 2 → Fin 3 := ![q1,q2]
    have he : Injective e := vec2_inj h12
    have hk0 : ∀ k,e k ≠ qo := fun k => by fin_cases k <;> simp [e,h01.symm,h02.symm]
    have hold : ∀ k,firstThree d (e k)=riseRest σ (s2' k) := fun k => by
      fin_cases k
      · exact hm1.symm
      · exact hm2.symm
    have h2 := rc_old_two_gen hν hε hs hn σ s2' hs2' e he qo hk0 hold dd hc hN decay x hx wt hwt hw1 pp ττ
    have hint : ∫ t in (0)..N,‖readML (prevSlots s2') (prevSlots_inj s2' hs2')
        (rdCol hν hε hs (fun k => t+0) (fun k => pp (e k)) (fun k => ττ (e k))) (x t)‖^2 ≤
          A^2*(5*(1+B)*(n:ℝ)^((9:ℝ)/10)) := by
      have hc2 : ContinuousOn (fun t => (A*brk n (t+0))^2) (uIcc 0 N) := by
        rw [uIcc_of_le hN]
        exact ((brk_cont n le_rfl).mono Icc_subset_Ici_self).const_smul (A^2) |>.congr fun t _ => by
          simp only [smul_eq_mul]; ring
      refine (intervalIntegral.integral_mono_on hN
        ((readML_rd_cont hν hε hs (prevSlots s2') (prevSlots_inj s2' hs2') (fun _ => 0) (fun k => pp (e k))
          (fun k => ττ (e k)) x hx).intervalIntegrable _ _) hc2.intervalIntegrable fun t ht => ?_).trans ?_
      · have := hTw t ht (prevSlots s2') (prevSlots_inj s2' hs2') t (fun k => t+0) ht.1 (fun k => by simp)
          (fun k => by simp; exact ht.2.trans hNT) (fun k => pp (e k)) (fun k => ττ (e k))
          (fun k => hττ (e k))
        have hbt := brk_nonneg n ht.1
        simp only [add_zero] at this ⊢
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      · simp_rw [mul_pow]
        rw [intervalIntegral.integral_const_mul]
        gcongr
        exact brk_sq_int hn hN hNB le_rfl
    have hsq : ∑ q,read3 (firstThree d) (firstThree_inj d) (fun k i => offCol U (pp k) (ττ k) i) Y q^2 ≤ TWO := by
      refine h2.trans ?_
      have : 0 ≤ 2*(physRowConst ν*physRowConst ν)*(13*EulerSum.mixedCost44 ν C) := by positivity
      simp only [TWO]
      gcongr
    exact (Real.sqrt_le_sqrt hsq).trans (le_add_of_nonneg_right hNOB)


end

end SlabHeat3D
