import SlabHeat3D.SplitBalance

/-! Exact single-cell increment and its compact-uniform drift consistency
on the original prepared Wiener paths. No independence or moment bounds
are needed for the deterministic part of this comparison. -/
namespace SlabHeat3D
open MeasureTheory Filter Set Metric
open scoped NNReal BigOperators Topology ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

def hamVelocity (ν g ε a : ℝ) (x : Phase n M) : Phase n M :=
  let P := (a/2) • slabForce ν g ε x.1 + x.2
  (P,(1/2:ℝ) • (slabForce ν g ε x.1 + slabForce ν g ε (a • P+x.1)))

private theorem verlet_increment (ν g ε a : ℝ) (x : Phase n M) :
    verletStep ν g ε a x = x+a • hamVelocity ν g ε a x := by
  ext j <;> simp [verletStep,forceKick,freeStep,hamVelocity,smul_eq_mul,Pi.smul_apply,Pi.add_apply] <;> ring

private def drag (p : Field n M) : Field n M := fun j => friction j*p j
private def noiseDrift (a : ℝ) (p w : Field n M) : Field n M :=
  -((1+|a|/2)⁻¹) • (drag p+(1/2:ℝ) • w)

omit [NeZero M] in
private theorem raw_bath (hn : 0<n) (x : Phase n M) (z : PreparedSample n M) (t : ℝ≥0) {h : ℝ≥0} (hh : 0<h) :
    let w := (actualDrive 0 z ((t+h:ℝ≥0):ℝ)-actualDrive 0 z (t:ℝ)).2
    reservoirMidpoint h x (fun i => standardizedBath i t h z) =
      x+((0,w) : Phase n M)+(h:ℝ) • (0,noiseDrift (h:ℝ) x.2 w) := by
  let w := (actualDrive 0 z ((t+h:ℝ≥0):ℝ)-actualDrive 0 z (t:ℝ)).2
  let y := reservoirMidpoint h x (fun i => standardizedBath i t h z)
  have hgeo : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro he; have := congrArg Fin.val he; change 0=n at this; omega
  have hw (i : BathPort M) : w (heatSite i) = Real.sqrt 2 * bathIncrement i t h z := by
    rcases i with ⟨b,a⟩
    cases b <;> simp [w,actualDrive,bathKick,faceRecord,heatSite,left,right,hgeo,Ne.symm hgeo,bathIncrement,portBrownian,mul_sub]
  have hd : 1+(h:ℝ)/2 ≠ 0 := by positivity
  have hface (i : BathPort M) : y.2 (heatSite i) =
      x.2 (heatSite i)+w (heatSite i)+(h:ℝ)*noiseDrift (h:ℝ) x.2 w (heatSite i) := by
    have H := reservoirMidpoint_original_increment hn x z i t hh
    change y.2 (heatSite i)-x.2 (heatSite i) = -(h:ℝ)*(x.2 (heatSite i)+y.2 (heatSite i))/2+_ at H
    rw [← hw] at H
    have hfr : friction (heatSite (n:=n) i)=1 := by rcases i with ⟨b,a⟩; cases b <;> simp [heatSite,left,right,hgeo,Ne.symm hgeo,friction]
    simp only [noiseDrift,Pi.smul_apply,Pi.add_apply,smul_eq_mul,drag,hfr,one_mul,abs_of_nonneg h.coe_nonneg]
    field_simp
    linear_combination 2*H
  apply Prod.ext
  · change x.1 = x.1+0+(h:ℝ) • 0; simp
  · funext j
    change y.2 j = x.2 j+w j+(h:ℝ)*noiseDrift (h:ℝ) x.2 w j
    rcases j with ⟨k,b⟩
    by_cases hl : k=0
    · subst k; exact hface (false,b)
    by_cases hr : k=Fin.last n
    · subst k; exact hface (true,b)
    have hzero : w (k,b)=0 := by simp [w,actualDrive,bathKick,hl,hr]
    change (reservoirMidpoint ..).2 (k,b) = _
    rw [reservoirMidpoint_interior _ _ _ _ hl hr]
    simp [noiseDrift,drag,hzero,friction,hl,hr]

def cellVelocity (ν g ε a : ℝ) (x : Phase n M) (w : Field n M) : Phase n M :=
  let u := hamVelocity ν g ε (a/2) x
  let A := x+(a/2) • u
  let b : Phase n M := (0,noiseDrift a A.2 w)
  let B := A+(0,w)+a • b
  (1/2:ℝ) • u + b + (1/2:ℝ) • hamVelocity ν g ε (a/2) B

theorem splitCell_original_increment (hn : 0<n) (ν g ε : ℝ) (x : Phase n M) (z : PreparedSample n M)
    (t : ℝ≥0) {h : ℝ≥0} (hh : 0<h) :
    let w := (actualDrive 0 z ((t+h:ℝ≥0):ℝ)-actualDrive 0 z (t:ℝ)).2
    (splitCell ν g ε h (x,fun i => standardizedBath i t h z)).2 =
      x+(0,w)+(h:ℝ) • cellVelocity ν g ε (h:ℝ) x w := by
  unfold splitCell; dsimp only; rw [verlet_increment,raw_bath hn _ z t hh,verlet_increment]
  dsimp only [cellVelocity]
  simp only [smul_add,smul_smul,mul_one_div]
  module

theorem cellVelocity_zero (ν g ε : ℝ) (x : Phase n M) :
    cellVelocity ν g ε 0 x 0 = slabDrift ν g ε x := by
  have hf (j) : slabForce ν g ε x.1 j = -positionD j (energy ν g ε) x := by
    rw [show positionD j (energy ν g ε) x = _ from position_energy_direction ν g ε x.1 x.2 _]; rfl
  ext j <;> simp [cellVelocity,hamVelocity,noiseDrift,slabDrift,drag,hf,Pi.smul_apply,smul_eq_mul] <;> ring

theorem cellVelocity_consistent (ν g ε R : ℝ) {e : ℝ} (he : 0<e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Phase n M, ‖x‖ ≤ R → ∀ a : ℝ, |a|<δ →
      ∀ w : Field n M, ‖w‖<δ → dist (cellVelocity ν g ε a x w) (slabDrift ν g ε x) < e := by
  let V := fun y : ℝ × Phase n M × Field n M => cellVelocity ν g ε y.1 y.2.1 y.2.2
  have hV : Continuous V := by
    have hf := slabForce_continuous (n:=n) (M:=M) ν g ε
    have hdrag : Continuous (drag (n:=n) (M:=M)) := continuous_pi (fun j => continuous_const.mul (continuous_apply j))
    dsimp only [V,cellVelocity,hamVelocity,noiseDrift]
    fun_prop (disch := intros; positivity)
  let A := (Metric.closedBall (0:ℝ) 1) ×ˢ ((Metric.closedBall (0 : Phase n M) R) ×ˢ (Metric.closedBall (0 : Field n M) 1))
  have hk : IsCompact A := (isCompact_closedBall ..).prod ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuousOn_iff.mp (hk.uniformContinuousOn_of_continuous hV.continuousOn) e he
  refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
  intro x hx a ha w hw
  have hx' : x ∈ Metric.closedBall 0 R := by simpa using hx
  have ha' : a ∈ Metric.closedBall 0 1 := by simpa [Real.dist_eq] using (ha.trans_le (min_le_right ..)).le
  have hw' : w ∈ Metric.closedBall 0 1 := by simpa using (hw.trans_le (min_le_right ..)).le
  rw [← cellVelocity_zero ν g ε x]
  apply H (a,x,w) ⟨ha',hx',hw'⟩ (0,x,0) ⟨by simp,hx',by simp⟩
  simpa [Prod.dist_eq,Real.dist_eq,dist_zero_right] using
    (max_lt (ha.trans_le (min_le_left ..)) (max_lt hd (hw.trans_le (min_le_left ..))))

end
end SlabHeat3D
