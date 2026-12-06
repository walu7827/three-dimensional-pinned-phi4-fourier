import SlabHeat3D.SiteSlitBanks
import SlabHeat3D.InversionByBanks
import SlabHeat3D.JointMirrorContour
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def siteSlitDensity (i j : Site n M) (J : ℕ) (t : ℝ) :=
  signedBankDensity (siteFiniteBank hν hε hs i j J 1) (siteFiniteBank hν hε hs i j J (-1)) t

def siteSlitReading (i j : Site n M) (J : ℕ) (t : ℝ) :=
  ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ y : ℝ,siteSlitDensity hν hε hs i j J t y)

/-- Exact deformation for the physical site synthesis. Bands may overlap.
Each mode takes its own bank values, with the original transverse phase. -/
theorem physical_site_slit_identity {ν : ℝ} (hν : 0<ν) :
    ∃ E : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
      (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (i j : Site n M) (J : ℕ) (η t : ℝ),0<η → 0≤t →
    let g := fun x y => siteFiniteGreen hν hε hs i j (verticalPoint x y) J/verticalPoint x y
    (∀ (k : Face M) (z : ℂ),|z.re|≤η → z∈offBulkBands (slabBulkMass hν hε hs n M k) →
      DifferentiableAt ℂ (finiteModeValue hν hε hs k j.1 i.1 J) z) →
    (∀ x : ℝ,|x|=η → Integrable (fun y => Complex.exp (verticalPoint x y*t)*g x y)) →
    Continuous (siteSlitDensity hν hε hs i j J t) ∧ Integrable (siteSlitDensity hν hε hs i j J t) ∧
    siteSlitReading hν hε hs i j J t=
      siteFiniteGreen hν hε hs i j 0 J+lineIntegral (-η) t (g (-η))-lineIntegral η t (g η) := by
  obtain ⟨E,ep,sm,trace⟩ := physical_site_bank_trace hν
  refine ⟨E,ep,sm,?_⟩
  intro n M inst ε hε he hs i j J η t hp ht g hol inte
  let G := fun z => siteFiniteGreen hν hε hs i j z J
  have zero : DifferentiableAt ℂ G 0 := by
    apply site_finite_differentiable
    intro k
    have dp := (sq_pos_of_pos hν).trans_le (physical_background_interval (n:=n) hν hε he hs k).1
    exact hol k 0 (by simpa using hp.le) (Or.inr (Or.inl (by simpa using dp)))
  have bank (x y : ℝ) (hx : x≠0) := trace n M ε hε he hs i j J x y hx
    (fun k => hol k _ (by simpa [verticalPoint] using hp.le))
  apply inversion_by_banks hp ht G _ _ zero
    (fun z strip nz => site_finite_differentiable hν hε hs i j J z
      (fun k => hol k z strip (Or.inl nz))) _ _ _ (high_site_finite hν hε hs i j J) inte
  · intro y
    rw [←site_bank_same_side hν hε hs i j J 1 y hp,mul_one]
    exact bank η y hp.ne'
  · intro y
    rw [←site_bank_same_side hν hε hs i j J (-1) y hp,mul_neg_one]
    exact bank (-η) y (neg_ne_zero.mpr hp.ne')
  · obtain ⟨Y,h⟩ := site_banks_agree_high hν hε hs i j J
    exact ⟨Y,fun y hy => ⟨h y hy 1,h y hy (-1)⟩⟩

/-- No contour hypotheses remain in this approximation to the uncut
Hartree readout. Only the explicit, compactly supported bank jump remains. -/
theorem physical_hartree_slit_reconstruction {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ η E c D K : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<c ∧ 0<D ∧ 0<K ∧
    ∃ J N : ℕ,0<J ∧ ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε)
    (_ : ε≤E) (hs : 3*ε<ν^4) (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let hg : (0:ℝ)≤1 := by norm_num
    let U := hartreeEnergyRoot n M hν hg hε hs
    Continuous (siteSlitDensity hν hε hs i j J t) ∧ Integrable (siteSlitDensity hν hε hs i j J t) ∧
    ‖(positionReading U U⁻¹ t i j:ℂ)-siteSlitReading hν hε hs i j J t‖
      ≤D*Real.exp (-c*(n:ℝ))+K*Real.exp (-η*t) := by
  obtain ⟨η,e,c,D,K,R,hp,ep,sm,cp,dp,kp,rp,_,J,N,jp,joint⟩ := physical_hartree_joint_contour hν hb
  obtain ⟨e',ep',_,shift⟩ := physical_site_slit_identity hν
  refine ⟨η,min e e',c,D,K,hp,lt_min ep ep',?_,cp,dp,kp,J,N,jp,?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0:ℝ)≤3)).trans_lt sm
  intro n M inst hn ε hε he hs i j t ht hw hg U
  obtain ⟨hol,inte,_,circ⟩ := joint n M hn ε hε (he.trans (min_le_left ..)) hs i j t ht hw
  obtain ⟨zero,err⟩ := circ R rp le_rfl
  obtain ⟨cont,integrable,eq⟩ := shift n M ε hε (he.trans (min_le_right ..)) hs i j J η t hp ht hol inte
  refine ⟨cont,integrable,?_⟩
  have alg (a b c d : ℂ) (h : a+d=0) : a+b-c=b-c-d := by linear_combination h
  rw [eq,alg _ _ _ _ zero]
  exact err

end
end SlabHeat3D
