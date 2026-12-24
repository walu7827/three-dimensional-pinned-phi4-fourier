import SlabHeat3D.M4PosLocal

/-!
# M4: locality of the two-time covariance with a momentum reading column

directional.tex, proof of le:dir-return: the weights on read slots are expanded in physical rows,
so the reading columns are position or momentum columns at offset sites. `posflow_local_gen` is
`posflow_local` with the second row any physical column `siteReadingRow U^{-1} q i`
(the momentum column is the unit at `(p,i)`).
-/

namespace SlabHeat3D
open Finset Matrix FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- **Locality of the two-time covariance of a position row and a physical column.** -/
theorem posflow_local_gen {ν : ℝ} (hν : 0<ν) :
    ∃ C κ μ : ℝ,0 ≤ C ∧ 0 ≤ κ ∧ 0<μ ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4)
      {t : ℝ},0 ≤ t → ∀ (q : Bool) (l i : Site n M),
      |energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l ⬝ᵥ
          mflow (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)) t
            (siteReadingRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ q i)| ≤
        C*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)) := by
  obtain ⟨κ,μf,hκ,hμf,hfl⟩ := flow_locality hν
  obtain ⟨t0,ht0,L,hL,hdec⟩ := EulerSum.roots_decay215 hν
  set μ := min t0 μf/2
  have hμ : 0<μ := by positivity
  have hμ1 : 2*μ ≤ t0 := by have := min_le_left t0 μf; simp only [μ]; linarith
  have hμ2 : 2*μ ≤ μf := by have := min_le_right t0 μf; simp only [μ]; linarith
  set S := 2*(2*(1+1/μ))^3
  set L' := max L 1
  have hL' : 0<L' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨L'^2*S^2,κ,μ,by positivity,hκ,hμ,?_⟩
  intro n M _ ε hε hs t ht q l i
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set D := energyDriftMatrix U
  set F : SlabCoord (Site n M) → SlabCoord (Site n M) → ℝ := fun b c => (mflow Dᵀ t (Pi.single c 1)) b
  have hF : ∀ b c,|F b c| ≤ Real.exp (t*κ)*Real.exp (-(μf*coordDist b c)) := fun b c => hfl n M hε hs ht b c
  -- the rows of `U^{-1}` decay from their site
  have hrow : ∀ x : Site n M,∀ b,|energyPositionRow U⁻¹ x b| ≤ L*Real.exp (-(t0*coordDist (.inl x) b)) := by
    intro x b
    rcases b with b|b
    · have := (hdec n M hε hs x b).2
      simpa [energyPositionRow,coordDist,coordSite,neg_mul] using this
    · simp [energyPositionRow]; positivity
  have hrow' : ∀ x : Site n M,∀ b,|energyPositionRow U⁻¹ x b| ≤ L'*Real.exp (-(t0*coordDist (.inl x) b)) :=
    fun x b => (hrow x b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hrowq : ∀ b,|siteReadingRow U⁻¹ q i b| ≤ L'*Real.exp (-(t0*coordDist (.inl i) b)) := by
    intro b
    cases q
    · rw [show siteReadingRow U⁻¹ false i=energyPositionRow U⁻¹ i from funext fun c => by rcases c with c|c <;> rfl]
      exact hrow' i b
    · rcases b with b|b
      · simp [siteReadingRow,chartEntry]; positivity
      · by_cases hib : i=b
        · subst hib
          have h0 : coordDist (.inl i : SlabCoord (Site n M)) (.inr i)=0 := slab_distance_self _
          simp [siteReadingRow,chartEntry,h0]
          exact le_max_right _ _
        · simp [siteReadingRow,chartEntry,hib]; positivity
  -- the entry as a double sum
  have hlin : ∀ v : SlabCoord (Site n M) → ℝ,mflow Dᵀ t v=∑ c,v c • mflow Dᵀ t (Pi.single c 1) := by
    intro v
    conv_lhs => rw [show v=∑ c,v c • (Pi.single c 1 : SlabCoord (Site n M) → ℝ) by
      funext a; simp [Finset.sum_apply,Pi.single_apply]]
    rw [map_sum]; simp_rw [map_smul]
  have he : energyPositionRow U⁻¹ l ⬝ᵥ mflow D t (siteReadingRow U⁻¹ q i)=
      ∑ b,∑ c,siteReadingRow U⁻¹ q i b*(energyPositionRow U⁻¹ l c*F b c) := by
    rw [dotProduct_comm,mflow_dual,hlin]
    simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,F]
  rw [he]
  have hdist : ∀ b c,coordDist (.inl l : SlabCoord (Site n M)) (.inl i) ≤
      coordDist (.inl i) b+coordDist b c+coordDist (.inl l) c := by
    intro b c
    have h1 := coordDist_tri (.inl l : SlabCoord (Site n M)) c (.inl i)
    have h2 := coordDist_tri c b (.inl i : SlabCoord (Site n M))
    have hs1 : ∀ a a' : SlabCoord (Site n M),coordDist a a'=coordDist a' a := fun a a' => by
      unfold coordDist slabDistance; rw [slab_steps_symm]
    rw [hs1 c (.inl i),hs1 b (.inl i)] at *
    rw [hs1 c b] at h2
    linarith
  have hpt : ∀ b c,|siteReadingRow U⁻¹ q i b*(energyPositionRow U⁻¹ l c*F b c)| ≤
      L'^2*Real.exp (t*κ)*(Real.exp (-(μ*slabDistance l i))*
        (Real.exp (-μ*coordDist (.inl i) b)*Real.exp (-μ*coordDist b c))) := by
    intro b c
    rw [abs_mul,abs_mul]
    have h1 := hrowq b; have h2 := hrow' l c; have h3 := hF b c
    have hd0 : 0 ≤ coordDist (.inl i : SlabCoord (Site n M)) b := by unfold coordDist slabDistance; positivity
    have hd1 : 0 ≤ coordDist b c := by unfold coordDist slabDistance; positivity
    have hd2 : 0 ≤ coordDist (.inl l : SlabCoord (Site n M)) c := by unfold coordDist slabDistance; positivity
    have hdl := hdist b c
    have hsl : slabDistance l i=coordDist (.inl l : SlabCoord (Site n M)) (.inl i) := rfl
    calc abs (siteReadingRow U⁻¹ q i b)*(abs (energyPositionRow U⁻¹ l c)*abs (F b c))
        ≤ (L'*Real.exp (-(t0*coordDist (.inl i) b)))*((L'*Real.exp (-(t0*coordDist (.inl l) c)))*
            (Real.exp (t*κ)*Real.exp (-(μf*coordDist b c)))) := by
          gcongr
      _ = L'^2*Real.exp (t*κ)*Real.exp (-(t0*coordDist (.inl i) b)-t0*coordDist (.inl l) c-μf*coordDist b c) := by
          rw [show -(t0*coordDist (.inl i) b)-t0*coordDist (.inl l) c-μf*coordDist b c=
            -(t0*coordDist (.inl i) b)+(-(t0*coordDist (.inl l) c)+-(μf*coordDist b c)) by ring,
            Real.exp_add,Real.exp_add]; ring
      _ ≤ L'^2*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)+(-μ*coordDist (.inl i) b+-μ*coordDist b c)) := by
          gcongr
          rw [hsl]
          nlinarith [mul_le_mul_of_nonneg_left hdl hμ.le,mul_le_mul_of_nonneg_right hμ1 hd0,
            mul_le_mul_of_nonneg_right hμ1 hd2,mul_le_mul_of_nonneg_right hμ2 hd1]
      _ = _ := by rw [Real.exp_add,Real.exp_add]
  calc |∑ b,∑ c,siteReadingRow U⁻¹ q i b*(energyPositionRow U⁻¹ l c*F b c)|
      ≤ ∑ b,∑ c,L'^2*Real.exp (t*κ)*(Real.exp (-(μ*slabDistance l i))*
          (Real.exp (-μ*coordDist (.inl i) b)*Real.exp (-μ*coordDist b c))) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun c _ => hpt b c))
    _ = L'^2*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i))*
          ∑ b,Real.exp (-μ*coordDist (.inl i) b)*∑ c,Real.exp (-μ*coordDist b c) := by
        simp only [mul_sum]; refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
    _ ≤ L'^2*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i))*(S*S) := by
        gcongr
        calc ∑ b,Real.exp (-μ*coordDist (.inl i) b)*∑ c,Real.exp (-μ*coordDist b c)
            ≤ ∑ b,Real.exp (-μ*coordDist (.inl i) b)*S :=
              sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (coord_exponential_sum b hμ) (Real.exp_pos _).le
          _ ≤ S*S := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (coord_exponential_sum _ hμ) (by positivity)
    _ = _ := by ring

end

end SlabHeat3D
