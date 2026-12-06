import SlabHeat3D.AngularAverages
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {M : ℕ} [NeZero M]

theorem face_grid_iterated (x : Face M) (f : ℂ → ℂ → ℂ) :
    faceModeAverage x (fun k => f (transverseFrequency k.1) (transverseFrequency k.2))=
      gridMean x.2 (fun y => gridMean x.1 (fun z => f z y)) := by
  unfold faceModeAverage gridMean faceCharacter
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [neg_add,AddChar.map_add_eq_mul,mul_div_assoc',mul_sum,←sum_div]
  rw [div_div,sq]
  congr 1
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  ring

theorem grid_mean_strip {r K : ℝ} (x : ZMod M) (f : ℂ → ℂ → ℂ)
    (h : ∀ t : ℝ,StripData r K (f t)) :
    StripData r K (fun y => gridMean x (fun z => f z y)) := by
  constructor
  · intro y
    change (∑ k : ZMod M,ZMod.stdAddChar (-(k*x))*f (transverseFrequency k) (y+2*π))/(M:ℂ)=_
    unfold gridMean
    apply congrArg (fun v : ℂ => v/(M:ℂ))
    apply sum_congr rfl; intro k _; rw [(h _).periodic]
  · intro y hy
    apply DifferentiableAt.div_const
    exact DifferentiableAt.fun_sum (fun k _ => (differentiableAt_const _).mul ((h _).diff y hy))
  · intro y hy
    have mp : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    rw [gridMean,norm_div,Complex.norm_natCast,div_le_iff₀ mp]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g:=fun _ => K) (fun k _ => ?_)).trans_eq
    · simp [ZMod.card,mul_comm]
    · rw [norm_mul,AddChar.norm_apply,one_mul]; exact (h _).bound y hy

def planeCoeff (f : ℂ → ℂ → ℂ) (l m : ℤ) :=
  modeCoeff (fun y => modeCoeff (fun z => f z y) l) m

def imageBox (x : Face M) (H : ℕ) (f : ℂ → ℂ → ℂ) :=
  ∑ j ∈ nearImages H, ∑ i ∈ nearImages H,planeCoeff f (imageIndex x.1 i) (imageIndex x.2 j)

def boxTail (r K : ℝ) (H M : ℕ) :=
  (1+((nearImages H).card:ℝ))*imageTail r K H M

/-- Two successive exact sampling identities, truncated with their
absolute tails. Only the retained finite sums move through integrals. -/
theorem transverse_image_error {r K : ℝ} (rp : 0<r) (kp : 0≤K) (x : Face M) (H : ℕ)
    (f : ℂ → ℂ → ℂ) (hc : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    (hx : ∀ y : ℝ,StripData r K (fun z => f z y))
    (hy : ∀ z : ℝ,StripData r K (f z)) :
    ‖faceModeAverage x (fun k => f (transverseFrequency k.1) (transverseFrequency k.2))-
      imageBox x H f‖≤boxTail r K H M := by
  let g := fun y => gridMean x.1 (fun z => f z y)
  let a := fun i y => modeCoeff (fun z => f z y) (imageIndex x.1 i)
  have ac (i : ℤ) : Continuous (fun y : ℝ => a i y) :=
    continuous_mode_coeff _ (f:=fun (y : ℝ) z => f z y) (hc.comp continuous_swap)
  have gs : StripData r K g := grid_mean_strip x.1 f hy
  have single (j : ℤ) :
      ‖modeCoeff g (imageIndex x.2 j)-
        ∑ i ∈ nearImages H,planeCoeff f (imageIndex x.1 i) (imageIndex x.2 j)‖≤ imageTail r K H M := by
    have e := mode_coeff_dist (imageIndex x.2 j) (gs.real_continuous rp)
      (g:=fun y => ∑ i ∈ nearImages H,a i y) (continuous_finset_sum _ (fun i _ => ac i))
      (fun y => grid_truncation rp kp (hx y) x.1 H)
    rw [mode_coeff_sum _ _ a ac] at e
    exact e
  rw [face_grid_iterated,imageBox]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ nearImages H,modeCoeff g (imageIndex x.2 j)) _).trans
  rw [←sum_sub_distrib,boxTail,add_mul,one_mul]
  apply add_le_add (grid_truncation rp kp gs x.2 H)
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => single j)).trans_eq (by simp))

end
end SlabHeat3D
