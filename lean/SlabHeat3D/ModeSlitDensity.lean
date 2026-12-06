import SlabHeat3D.PhysicalSlitInversion
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem continuous_regular_bank {x : ℝ} (hx : x≠0) {G : ℂ → ℂ} {B : ℝ → ℂ}
    (d0 : DifferentiableAt ℂ G 0)
    (hol : ∀ z : ℂ,z.re∈uIcc 0 x → z.re≠0 → DifferentiableAt ℂ G z)
    (trace : ∀ y,Tendsto G (𝓝[openBank x] (verticalPoint 0 y)) (𝓝 (B y))) :
    Continuous (bankSlope G B) := by
  obtain ⟨H,hc,_,_,ax⟩ := half_strip_extension hx d0 hol trace
  rw [←funext ax]
  exact hc.comp_continuous (continuous_vertical_point 0) (fun _ => ⟨left_mem_uIcc,trivial⟩)

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def modeSlitDensity (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t : ℝ) :=
  signedBankDensity (finiteModeBank hν hε hs k i j J 1) (finiteModeBank hν hε hs k i j J (-1)) t

theorem mode_slit_support (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t y : ℝ)
    (nz : modeSlitDensity hν hε hs k i j J t y≠0) :
    let d := slabBulkMass hν hε hs n M k
    d<y^2 ∧ y^2<d+4 := by
  intro d
  have ne : finiteModeBank hν hε hs k i j J 1 y≠finiteModeBank hν hε hs k i j J (-1) y := by
    intro e; exact nz (by simp [modeSlitDensity,signedBankDensity,e])
  have outside : ¬(y^2<d ∨ d+4<y^2) := by
    intro h; apply ne; unfold finiteModeBank; dsimp only; rw [if_pos h,if_pos h]
  have edge : ¬(y^2=d ∨ y^2=d+4) := by
    intro h; apply ne; unfold finiteModeBank; dsimp only; rw [if_neg outside,if_neg outside,if_pos h,if_pos h]
  grind

theorem continuous_physical_mode_jump {ν : ℝ} (hν : 0<ν) :
    ∃ E : ℝ,0<E ∧ 3*E<ν^4 ∧ ∀ (n M : ℕ) [NeZero M]
      (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
      (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t : ℝ),
      Continuous (modeSlitDensity hν hε hs k i j J t) := by
  obtain ⟨σ,e,sp,ep,sm,hol⟩ := physical_finite_mirror_strip hν
  obtain ⟨e',ep',_,trace⟩ := physical_mode_bank_trace hν
  refine ⟨min e e',lt_min ep ep',(mul_le_mul_of_nonneg_left (min_le_left ..)
    (by norm_num : (0:ℝ)≤3)).trans_lt sm,?_⟩
  intro n M inst ε hε he hs k i j J t
  let G := finiteModeValue hν hε hs k i j J
  let B := finiteModeBank hν hε hs k i j J
  have h := hol n M ε hε (he.trans (min_le_left ..)) hs k i j J
  have dp := (sq_pos_of_pos hν).trans_le (physical_background_interval (n:=n) hν hε he hs k).1
  have d0 : DifferentiableAt ℂ G 0 := h 0 (by simpa using sp.le) (Or.inr (Or.inl (by simpa using dp)))
  have cont (s : ℝ) (sn : |s|=1) : Continuous (bankSlope G (B s)) := by
    have ax : |σ*s|=σ := by rw [abs_mul,abs_of_pos sp,sn,mul_one]
    have xn : σ*s≠0 := abs_pos.mp (ax.symm ▸ sp)
    apply continuous_regular_bank xn d0
      (fun z hz nz => h z ((abs_le_bank_width hz).trans_eq ax) (Or.inl nz))
    intro y
    have eq : B s y=B (σ*s) y := by
      have q : 0<σ*s*y ↔ 0<s*y := by rw [mul_assoc,mul_pos_iff_of_pos_left sp]
      simp only [B,finiteModeBank,q]
    rw [eq]
    exact trace n M ε hε (he.trans (min_le_right ..)) hs k i j J _ y xn
      (h _ (by simpa [verticalPoint] using sp.le))
  have eq : modeSlitDensity hν hε hs k i j J t=fun y =>
      -Complex.exp (verticalPoint 0 y*t)*(bankSlope G (B 1) y-bankSlope G (B (-1)) y) := by
    funext y
    change -Complex.exp (verticalPoint 0 y*t)*(B 1 y-B (-1) y)/verticalPoint 0 y=_
    by_cases hy : y=0
    · subst y; simp [bankSlope,show verticalPoint 0 0=0 from rfl]
    simp only [bankSlope,if_neg hy]; ring
  rw [eq]
  exact (((continuous_vertical_point 0).mul continuous_const).cexp.neg).mul
    ((cont 1 (by norm_num)).sub (cont (-1) (by norm_num)))

end
end SlabHeat3D
