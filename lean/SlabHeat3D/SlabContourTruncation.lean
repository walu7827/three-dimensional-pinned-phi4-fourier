import SlabHeat3D.BallisticMirrorError
import SlabHeat3D.ReflectedSlabReadout
namespace SlabHeat3D
open Complex Finset MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- A total selector. Its fallback is unused on the two contours and at zero. -/
def contourSmallRoot (d : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ ρ : ℂ,ρ≠0 ∧ ‖ρ‖<1 ∧ bulkRelation d z ρ then h.choose else 0

theorem contour_small_root_spec {d : ℝ} (hd : 0<d) {z : ℂ} (line : z.re≠0 ∨ z=0) :
    let ρ := contourSmallRoot d z
    ρ≠0 ∧ ‖ρ‖<1 ∧ bulkRelation d z ρ := by
  have ex := contour_root_exists hd line
  simp only [contourSmallRoot,dif_pos ex]; exact ex.choose_spec

def faceModeAverage {M : ℕ} [NeZero M] (x : Face M) (f : Face M → ℂ) :=
  (∑ k,faceCharacter k x*f k)/(M:ℂ)^2

theorem face_mode_average_bound {M : ℕ} [NeZero M] (x : Face M) (f : Face M → ℂ) {a : ℝ}
    (h : ∀ k,‖f k‖≤a) : ‖faceModeAverage x f‖≤a := by
  have hp : 0<(M:ℝ) := by exact_mod_cast (NeZero.pos M)
  unfold faceModeAverage
  rw [norm_div,norm_pow,Complex.norm_natCast]; apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  calc
    _ ≤ ∑ k : Face M, ‖faceCharacter k x*f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Face M,a := by apply sum_le_sum; intro k _; simpa [faceCharacter,ZMod.stdAddChar_apply] using h k
    _ = _ := by simp [pow_two,mul_comm]

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
def modeTruncationError (n M : ℕ) [NeZero M] (k : Face M) (i j : Fin (n+1)) (z : ℂ) (J : ℕ) :=
  (slabModePencil hν hε hs n M k z)⁻¹ i j-
    finiteMirrorGreen hν hε hs n M k z (contourSmallRoot (slabBulkMass hν hε hs n M k) z) i j J

/-- Static residual and absolute contour error for the original M⁻² site synthesis.
The nonnegative integral is controlled on each vertical line. Ordinary
absolute integrability is proved in SiteContourIntegral. -/
theorem physical_site_contour_truncation_on_narrow_lines {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ σ : ℝ,0<σ ∧ ∀ η : ℝ,0<η → η≤σ →
    ∃ E K : ℝ,0<E ∧ 3*E<ν^4 ∧ 0<K ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let err := fun k z => modeTruncationError hν hε hs n M k j.1 i.1 z J
    ‖faceModeAverage (i.2-j.2) (fun k => err k 0)‖≤K*Real.exp (-(n:ℝ)) ∧
    ∀ x : ℝ,|x|=η →
    (∫⁻ y : ℝ,ENNReal.ofReal ‖faceModeAverage (i.2-j.2) (fun k =>
      Complex.exp (verticalPoint x y*t)*err k (verticalPoint x y)/verticalPoint x y)‖)≤
      ENNReal.ofReal (K*Real.exp (-(n:ℝ))*Real.pi) := by
  obtain ⟨σ,sp,choose⟩ := ballistic_mirror_error_on_narrow_lines hν hb
  refine ⟨σ,sp,?_⟩
  intro η ep inside
  obtain ⟨E,K,Ep,sm,kp,J,N,jp,bound⟩ := choose η ep inside
  refine ⟨E,K,Ep,sm,kp,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs i j t ht htime err
  have pos (k : Face M) : 0<slabBulkMass hν hε hs n M k :=
    (sq_pos_of_pos hν).trans_le (physical_background_interval hν hε he hs k).1
  constructor
  · apply face_mode_average_bound; intro k
    obtain ⟨p,r,d⟩ := contour_small_root_spec (pos k) (z:=0) (Or.inr rfl)
    exact (bound n M hn ε hε he hs k j.1 i.1 t ht htime).1 _ p r.le d
  · intro x hx
    apply vertical_absolute_error (by positivity); intro y
    apply face_mode_average_bound; intro k
    have xn : x≠0 := fun h => by rw [h,abs_zero] at hx; linarith only [hx,ep]
    obtain ⟨p,r,d⟩ := contour_small_root_spec (pos k) (z:=verticalPoint x y) (Or.inl xn)
    exact (bound n M hn ε hε he hs k j.1 i.1 t ht htime).2 x y hx _ p r.le d

theorem physical_site_contour_truncation {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ η E K : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<K ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    let err := fun k z => modeTruncationError hν hε hs n M k j.1 i.1 z J
    ‖faceModeAverage (i.2-j.2) (fun k => err k 0)‖≤K*Real.exp (-(n:ℝ)) ∧
    ∀ x : ℝ,|x|=η →
    (∫⁻ y : ℝ,ENNReal.ofReal ‖faceModeAverage (i.2-j.2) (fun k =>
      Complex.exp (verticalPoint x y*t)*err k (verticalPoint x y)/verticalPoint x y)‖)≤
      ENNReal.ofReal (K*Real.exp (-(n:ℝ))*Real.pi) := by
  obtain ⟨σ,sp,choose⟩ := physical_site_contour_truncation_on_narrow_lines hν hb
  obtain ⟨E,K,data⟩ := choose σ sp le_rfl
  exact ⟨σ,E,K,sp,data⟩

end
end SlabHeat3D
