import SlabHeat3D.HartreeBoundaryLocalization
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

theorem hartree_boundary_profile_bound {ν g ε α : ℝ} (hν : 0<ν) (hg : 0≤g)
    (hε : 0≤ε) (hs : 3*ε<ν^4) (ha : 0≤α) (hd : 3*ε<ν^2*barrierMass ν g α) (i : I) :
    |hartreeProfile n M hν hg hε hs i-periodicHartreeValue hν hg hε n M hs|≤
      (2*g/(ν^2*barrierMass ν g α-3*ε))*endWeight α i := by
  let v := hartreeProfile n M hν hg hε hs
  let c := periodicHartreeValue hν hg hε n M hs
  let u := endWeight (n:=n) (M:=M) α
  let b (j : I) := |v j-c|/u j
  let B := Finset.univ.sup' Finset.univ_nonempty b
  have pν : 0<ν^2 := by positivity
  have pd : 0<ν^2*barrierMass ν g α := lt_of_le_of_lt (by positivity) hd
  have hd' : 0<barrierMass ν g α := pos_of_mul_pos_right pd pν.le
  have lb (j : I) : b j≤B := Finset.le_sup' b (Finset.mem_univ j)
  have hb : 0≤B := le_trans (div_nonneg (abs_nonneg _) (end_weight_pos α (0:I)).le) (lb 0)
  have gap (j : I) : |v j-c|≤B*u j := (div_le_iff₀ (end_weight_pos α j)).mp (lb j)
  obtain ⟨vp,vf,_⟩ := physical_hartree_self_consistent (n:=n) (M:=M) hν hg hε hs
  obtain ⟨cp,_,cf,_⟩ := physical_periodic_hartree_value hν hg hε n M hs
  have bound (j : I) : b j≤(3*ε*B+2*g)/(ν^2*barrierMass ν g α) := by
    apply (div_le_iff₀ (end_weight_pos α j)).mpr
    calc
      |v j-c| = |(hartreeMatrix ν g ε v)⁻¹ j j-(torusHartree ν g ε (fun _ => c))⁻¹ j j| :=
        congrArg abs (congrArg₂ (·-·) (vf j) (cf j))
      _ ≤ _ := open_torus_weighted_diagonal hν hg hε ha hd' hb (fun k => (vp k).1.le) (fun _ => cp.le)
        (fun k => (abs_sub_comm _ _).le.trans (gap k)) j
  have Bb : B≤(3*ε*B+2*g)/(ν^2*barrierMass ν g α) := Finset.sup'_le _ _ (fun j _ => bound j)
  have bs : B≤2*g/(ν^2*barrierMass ν g α-3*ε) := by
    apply (le_div_iff₀ (sub_pos.mpr hd)).mpr; linarith only [(le_div_iff₀ pd).mp Bb,show B*(ν^2*barrierMass ν g α-3*ε)=B*(ν^2*barrierMass ν g α)-3*ε*B by ring]
  exact (gap i).trans (mul_le_mul_of_nonneg_right bs (end_weight_pos α i).le)

theorem hartree_boundary_rate {ν g e : ℝ} (hν : 0<ν) (hg : 0≤g) (hs : 3*e<ν^4) :
    ∃ α : ℝ,0<α ∧ 3*e<ν^2*barrierMass ν g α := by
  let r := (ν^4-3*e)/(4*(g+1)*ν^2)
  have hr : 0<r := div_pos (sub_pos.mpr hs) (by positivity)
  refine ⟨Real.log (1+r),Real.log_pos (by linarith only [hr]),?_⟩
  have eq : r*(4*(g+1)*ν^2)=ν^4-3*e := (div_mul_cancel₀ _ (by positivity : 4*(g+1)*ν^2≠0))
  rw [barrierMass,Real.exp_log (by linarith only [hr] : 0<1+r)]
  nlinarith only [eq,mul_pos hr (sq_pos_of_pos hν),mul_nonneg hg (mul_pos hr (sq_pos_of_pos hν)).le]

/-- S4 (28). Constants are chosen before both sizes and before ε. -/
theorem physical_hartree_boundary_layer {ν g e : ℝ} (hν : 0<ν) (hg : 0≤g) (hs : 3*e<ν^4) :
    ∃ α : ℝ,0<α ∧ ∃ C : ℝ,0≤C ∧ ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0≤ε) (he : ε≤e)
      (i : Site n M),
      |3*ε*(hartreeProfile n M hν hg hε (lt_of_le_of_lt (by linarith) hs) i-
        periodicHartreeValue hν hg hε n M (lt_of_le_of_lt (by linarith) hs))|≤
      C*ε*endWeight α i := by
  obtain ⟨α,ha,hd⟩ := hartree_boundary_rate hν hg hs
  let D := ν^2*barrierMass ν g α
  refine ⟨α,ha,6*g/(D-3*e),div_nonneg (by positivity) (sub_pos.mpr hd).le,?_⟩
  intro n M inst ε hε he i
  have small : 3*ε<ν^4 := lt_of_le_of_lt (by linarith only [he]) hs
  have d : 3*ε<D := lt_of_le_of_lt (by linarith only [he]) hd
  have b := hartree_boundary_profile_bound hν hg hε small ha.le d i
  have m : 2*g/(D-3*ε)≤2*g/(D-3*e) := div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hd) (by linarith only [he])
  rw [abs_mul,abs_of_nonneg (show 0≤3*ε by positivity)]
  apply (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right m (end_weight_pos α i).le)) (by positivity)).trans_eq
  ring

end
end SlabHeat3D
