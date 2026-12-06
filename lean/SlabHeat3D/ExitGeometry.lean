import SlabHeat3D.ExitWave
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

def exitClock (ν ℓ : ℝ) (j : ℕ) (x : PacketPoint) :=
  ℓ*((firstSpan (exitSide x.2) x.1+j)/exitSpeed ν x.2)

private theorem end_side {k : ℝ} (hk : Real.sin k≠0) (j : ℕ) :
    firstWall true ((-1)^j*k)=imageWall (firstWall true k) j := by
  have a := return_wall true hk j
  have b := return_wall true (return_sine hk j) 0
  simp only [pow_zero,one_mul,imageWall] at b
  simpa using congrArg Bool.not (b.symm.trans a)

/-- At the j-th forward exit, tracing backwards from the outgoing face
has exactly j earlier reflections precisely on the original unit cell.
Only endpoints of the position interval are excluded. -/
theorem exit_geometry (p : 0<ν) (hl : 0<ℓ) (w : SlabWave)
    (hk : Real.sin (normalAngle w.1)≠0) (j : ℕ) (X : ℝ) (x0 : X≠0) (x1 : X≠1) :
    let r := exitClock ν ℓ j (X,w)
    let a := r/ℓ
    let k := exitWave j w
    let y := exitPoint k
    exitSide k=imageWall (exitSide w) j ∧ exitSpeed ν k=exitSpeed ν w ∧
    exitReflection ν k=exitReflection ν w ∧
    (X ∈ Ico (0:ℝ) 1 → 0<r) ∧
    (0<r → (rayCount ν false a y=j ↔ X ∈ Ico (0:ℝ) 1)) ∧
    (rayCount ν false a y=j →
      slabRay ν false a y=(X,w) ∧ rayEnergy ν false a y=exitReflection ν w ^ j) := by
  rcases w with ⟨u,y,z⟩
  let k := normalAngle u
  let d := limitingNormalMass ν y z
  let v := normalTravel d k
  let b := firstWall true k
  let c := imageWall b j
  let Y : ℝ := if c then 1 else 0
  let L := firstSpan b X+j
  let r := ℓ*(L/v)
  let K := (-1:ℝ)^j*k
  have hv : 0<v := normal_travel_pos (limit_mass_positive p y z) hk
  have va : v*(r/ℓ)=L := by unfold r; field_simp
  have side : firstWall true K=c := end_side hk j
  have rev : firstWall false K= !c := return_wall true hk j
  have reflectEq : wallReflectivity d K=wallReflectivity d k := by
    unfold K
    rcases neg_one_pow_eq_or ℝ j with h|h <;> simp [h,wallReflectivity,bandFrequency]
  have span : firstSpan (firstWall false K) Y=1 := by
    rw [rev]
    unfold Y
    cases c <;> norm_num [firstSpan]
  have pos : rayPosition d X (r/ℓ) true k j=Y := by
    change firstSpan c (L-v*(r/ℓ))=Y
    rw [va,sub_self]
    unfold Y
    cases c <;> norm_num [firstSpan]
  have pt : exitPoint ((K:WaveCircle),y,z)=(Y,(K:WaveCircle),y,z) := by
    rw [exitPoint,exit_side_coe,side]
  dsimp only
  refine ⟨(exit_side_coe K y z).trans side,(exit_speed_coe ν K y z).trans
    (return_travel d k j),(exit_reflection_coe ν K y z).trans reflectEq,?_,?_,?_⟩
  · intro hx
    have h : 0<firstSpan b X := by
      cases b
      · exact lt_of_le_of_ne hx.1 (Ne.symm x0)
      · exact sub_pos.mpr hx.2
    exact mul_pos hl (div_pos (add_pos_of_pos_of_nonneg h (Nat.cast_nonneg j)) hv)
  · intro hr
    change 0<r at hr
    change rayCount ν false (r/ℓ) (exitPoint ((K:WaveCircle),y,z))=j ↔ _
    rw [pt,ray_count_coe]
    change ⌊normalTravel d K*(r/ℓ)+1-firstSpan (firstWall false K) Y⌋₊=j ↔ _
    rw [return_travel,span,add_sub_cancel_right,va,Nat.floor_eq_iff
      (va ▸ (mul_pos hv (div_pos hr hl)).le)]
    unfold L firstSpan
    split <;> simp only [mem_Ico] <;> constructor <;> rintro ⟨a,h⟩ <;> constructor <;> grind
  · change rayCount ν false (r/ℓ) (exitPoint ((K:WaveCircle),y,z))=j → _
    intro h
    change slabRay ν false (r/ℓ) (exitPoint ((K:WaveCircle),y,z))=_ ∧
      rayEnergy ν false (r/ℓ) (exitPoint ((K:WaveCircle),y,z))=_
    rw [slabRay,rayEnergy,h,pt,ray_leg_coe,rayEndpoint]
    have back : rayPosition d Y (r/ℓ) false K j=X := by
      rw [←pos]
      exact return_position d X (r/ℓ) true hk j
    change (rayPosition d Y (r/ℓ) false K j,(((-1:ℝ)^j*K:ℝ):WaveCircle),y,z)=(X,u,y,z) ∧
      exitReflection ν ((K:WaveCircle),y,z)^j=_
    rw [back]
    have e : (-1:ℝ)^j*K=k := by
      unfold K
      rcases neg_one_pow_eq_or ℝ j with h|h <;> simp [h]
    rw [e,show (k:WaveCircle)=u from normal_angle_coe u,exit_reflection_coe ν K y z]
    exact ⟨rfl,congrArg (· ^ j) reflectEq⟩

end
end SlabHeat3D
