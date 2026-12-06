import SlabHeat3D.ImageRowBounds
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

variable {d b t : ℕ → ℝ} {s : Bool} {k D X T : ℝ} {j : ℕ}
    (h : InteriorRay d b t s k j D X T) (g : 𝓢(ℝ,ℂ))
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
local notation "P" => (fun n => (FlightData.mk (n:=n) (d n) s k (b n) g))
include h hg

/-- In the slab only image j survives at this observation time. All other
images are far from every physical row. -/
theorem InteriorRay.train_error {J : ℕ} (hj : j≤J) (l : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n : ℕ in atTop,∀ r ∈ Set.Icc (0:ℝ) n,
      ‖flightTrain (P n) J l (t n) r-frozenFlight (P n) j l (t n) r‖≤C*packetRowScale n := by
  obtain ⟨δ,hδ,a⟩ := h.bounds
  let f := fun i n r => flightPacket (P n) i l (t n) r-
    (if i=j then frozenFlight (P n) j l (t n) r else 0)
  have one (i : ℕ) (_ : i ∈ Finset.range (J+1)) :
      ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ r ∈ Set.Icc (0:ℝ) (n:ℕ),‖f i n r‖≤C*packetRowScale n := by
    by_cases e : i=j
    · subst i
      obtain ⟨C,hC,z⟩ := frozen_row_error (D:=D+1) (half_pos h.pos)
        (by positivity : 0≤|T|+1) g hg s k j l
      refine ⟨C,hC,?_⟩
      filter_upwards [a,z] with n hn zn
      intro r _
      simp only [f,if_true]
      exact zn _ hn.2.1 (b n) _ hn.2.2.1 r
    · obtain ⟨C,hC,z⟩ := h.distant_rows g hg i l hδ
      refine ⟨C,hC,?_⟩
      filter_upwards [a,z] with n hn zn
      intro r hr
      have u := other_image_far (P n) hn.1 e (t:=t n) hn.2.2.2 r hr
      simpa only [f,if_neg e,sub_zero,add_zero] using zn r 0 (by simp) u
  have z := finite_row_bound (A:=fun n r => r ∈ Set.Icc (0:ℝ) n)
    (f:=f) (w:=packetRowScale) (Finset.range (J+1)) one
  have mem : j ∈ Finset.range (J+1) := mem_range.mpr (by omega)
  simpa only [f,sum_sub_distrib,sum_ite_eq',if_pos mem,flightTrain] using z

theorem InteriorRay.wall_rows (J l : ℕ) (v : Bool) (x : ℝ) (hx : |x|≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,
      ‖flightTrain (P n) J l (t n) (wallRow n v+x)‖≤C*packetRowScale n := by
  obtain ⟨δ,hδ,a⟩ := h.bounds
  have one (i : ℕ) (_ : i ∈ Finset.range (J+1)) :
      ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ r : ℝ,r=wallRow n v →
        ‖flightPacket (P n) i l (t n) (r+x)‖≤C*packetRowScale n := by
    obtain ⟨C,hC,z⟩ := h.distant_rows g hg i l hδ
    refine ⟨C,hC,?_⟩
    filter_upwards [a,z] with n hn zn
    rintro _ rfl
    apply zn _ x hx
    by_cases e : i=j
    · subst i
      obtain ⟨u,w⟩ := active_image_interior (P n) hn.1 (j:=j) (t:=t n) hn.2.2.2
      cases v
      · exact (show δ*n≤ -(wallRow n false-flightCenter (P n) j (t n)) by
          simpa [wallRow] using u).trans (neg_le_abs _)
      · exact (show δ*n≤wallRow n true-flightCenter (P n) j (t n) by
          simp [wallRow]; linarith).trans (le_abs_self _)
    · exact other_image_far (P n) hn.1 e (t:=t n) hn.2.2.2 _
        (by cases v <;> simp [wallRow])
  have z := finite_row_bound (A:=fun n r => r=wallRow n v)
    (f:=fun i n r => flightPacket (P n) i l (t n) (r+x))
    (w:=packetRowScale) (Finset.range (J+1)) one
  simpa only [forall_eq,flightTrain] using z

theorem InteriorRay.single_image {J : ℕ} (hj : j≤J) (l : ℕ)
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] (p : ∀ n,Face (m n)) :
    Tendsto (fun n => cLength (siteFlight (P n) (p n) J l (t n)-
      flightLift (p n) (fun r : Fin (n+1) => frozenFlight (P n) j l (t n) r.val))) atTop (𝓝 0) := by
  obtain ⟨C,_,a⟩ := h.train_error g hg hj l
  simp only [siteFlight,lifted_difference]
  apply row_scale_limit (C:=C)
  filter_upwards [a] with n hn
  intro r
  exact hn _ ⟨Nat.cast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ r.isLt⟩

end
end SlabHeat3D
