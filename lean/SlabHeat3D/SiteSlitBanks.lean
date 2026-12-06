import SlabHeat3D.PhysicalSlitTrace
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def siteFiniteBank (i j : Site n M) (J : ℕ) (x y : ℝ) :=
  faceModeAverage (i.2-j.2) (fun k => finiteModeBank hν hε hs k j.1 i.1 J x y)

theorem site_bank_same_side (i j : Site n M) (J : ℕ) (x y : ℝ) {a : ℝ} (ha : 0<a) :
    siteFiniteBank hν hε hs i j J (a*x) y=siteFiniteBank hν hε hs i j J x y := by
  have e : 0<a*x*y ↔ 0<x*y := by rw [mul_assoc,mul_pos_iff_of_pos_left ha]
  simp only [siteFiniteBank,finiteModeBank,e]

theorem high_site_finite (i j : Site n M) (J : ℕ) :
    Tendsto (fun z => siteFiniteGreen hν hε hs i j z J) highImaginary (𝓝 0) := by
  have h (k : Face M) := high_finite_mode hν hε hs k
    ((sq_pos_of_pos hν).trans_le (physical_background_interval hν hε le_rfl hs k).1) j.1 i.1 J
  have e := (tendsto_finset_sum Finset.univ (fun k _ => (h k).const_mul (faceCharacter k (i.2-j.2)))).div_const ((M:ℂ)^2)
  simp only [mul_zero,Finset.sum_const_zero,zero_div] at e
  exact e

theorem site_banks_agree_high (i j : Site n M) (J : ℕ) :
    ∃ Y : ℝ,∀ y,Y≤|y| → ∀ x : ℝ,
      siteFiniteBank hν hε hs i j J x y=siteFiniteGreen hν hε hs i j (verticalPoint 0 y) J := by
  let D := ν^2+3*ε*(1/ν^2)+8
  refine ⟨|D|+5,?_⟩
  intro y hy x
  have eq (k : Face M) : finiteModeBank hν hε hs k j.1 i.1 J x y=
      finiteModeValue hν hε hs k j.1 i.1 J (verticalPoint 0 y) := by
    have d : slabBulkMass hν hε hs n M k≤D := (physical_background_interval hν hε le_rfl hs k).2
    have b : slabBulkMass hν hε hs n M k+4<y^2 := by
      nlinarith only [hy,d,sq_abs y,le_abs_self D,abs_nonneg D]
    unfold finiteModeBank; dsimp only; rw [if_pos (Or.inr b)]
  unfold siteFiniteBank
  simp_rw [eq]; rfl

theorem site_finite_differentiable (i j : Site n M) (J : ℕ) (z : ℂ)
    (hd : ∀ k : Face M,DifferentiableAt ℂ (finiteModeValue hν hε hs k j.1 i.1 J) z) :
    DifferentiableAt ℂ (fun w => siteFiniteGreen hν hε hs i j w J) z := by
  change DifferentiableAt ℂ (fun w => (∑ k : Face M,faceCharacter k (i.2-j.2)*
    finiteModeValue hν hε hs k j.1 i.1 J w)/(M:ℂ)^2) z
  apply DifferentiableAt.div_const
  exact DifferentiableAt.fun_sum (fun k _ => (hd k).const_mul _)

/-- All transverse modes have their own cuts. Only modes whose bands
contain the frequency contribute to the difference of the two traces. -/
theorem physical_site_bank_trace {ν : ℝ} (hν : 0<ν) :
    ∃ E : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
      (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (J : ℕ) (x y : ℝ),x≠0 →
    (∀ k : Face M,verticalPoint 0 y∈offBulkBands (slabBulkMass hν hε hs n M k) →
      DifferentiableAt ℂ (finiteModeValue hν hε hs k j.1 i.1 J) (verticalPoint 0 y)) →
    Tendsto (fun z => siteFiniteGreen hν hε hs i j z J) (𝓝[openBank x] (verticalPoint 0 y))
      (𝓝 (siteFiniteBank hν hε hs i j J x y)) := by
  obtain ⟨E,ep,sm,b⟩ := physical_mode_bank_trace hν
  refine ⟨E,ep,sm,?_⟩
  intro n M inst ε hε he hs i j J x y hx hol
  have h (k : Face M) := b n M ε hε he hs k j.1 i.1 J x y hx (hol k)
  exact (tendsto_finset_sum Finset.univ (fun k _ => (h k).const_mul (faceCharacter k (i.2-j.2)))).div_const ((M:ℂ)^2)

end
end SlabHeat3D
