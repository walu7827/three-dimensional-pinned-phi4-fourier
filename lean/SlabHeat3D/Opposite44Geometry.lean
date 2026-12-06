import SlabHeat3D.SlabRay
import SlabHeat3D.EndpointLeg
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

/-- R11 after (96). In the image coordinates of (47)–(49), equal
folded positions in the interior force an integral travelled distance. -/
theorem opposite44_hit {d X k a : ℝ} (hx : X ∈ Ioo (0:ℝ) 1)
    (hk : Real.sin k≠0) (s : Bool) (j l : ℕ)
    (h : rayPosition d X a s k j=rayPosition d X a (!s) k l) :
    ∃ b : ℕ,normalTravel d k*a=b := by
  have flip : firstWall (!s) k= !(firstWall s k) := by
    simpa [imageWall] using return_wall s hk 0
  let w := firstWall s k
  have e := image_normal_sign w j
  have f := image_normal_sign (!w) l
  rw [wave_sign_flip] at f
  unfold rayPosition rayGap at h
  rw [flip] at h
  change firstSpan (imageWall w j) (firstSpan w X+j-normalTravel d k*a)=
    firstSpan (imageWall (!w) l) (firstSpan (!w) X+l-normalTravel d k*a) at h
  have ne : imageWall w j≠imageWall (!w) l := by
    intro eq
    rw [←eq] at h
    have b : (j:ℝ)<l+1 ∧ (l:ℝ)<j+1 := by
      revert h
      generalize imageWall w j = v
      generalize w = u
      cases v <;> cases u <;> simp only [firstSpan,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,if_true,if_false] <;> intro h <;> constructor <;> linarith [hx.1,hx.2]
    have q : j=l := by
      have r : j<l+1 ∧ l<j+1 := by exact_mod_cast b
      omega
    subst l
    rw [←eq,e] at f
    revert f
    cases w <;> norm_num [waveSign]
  have eq : imageWall (!w) l= !(imageWall w j) := by
    revert ne
    cases imageWall w j <;> cases imageWall (!w) l <;> decide
  rw [eq,wave_sign_flip,mul_neg,neg_inj] at f
  have t : (-1:ℝ)^j=(-1:ℝ)^l := mul_right_cancel₀
    (by cases imageWall w j <;> norm_num [waveSign]) (e.trans f.symm)
  have even : Even (j+l) := by
    apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).mp
    rw [pow_add,t]
    rcases neg_one_pow_eq_or ℝ l with r|r <;> rw [r] <;> norm_num
  obtain ⟨b,hb⟩ := even
  have u : (j:ℝ)+l=b+(b:ℝ) := by exact_mod_cast hb
  refine ⟨b,?_⟩
  rw [eq] at h
  revert h
  generalize imageWall w j = v
  generalize w = u₀
  cases v <;> cases u₀ <;> simp only [firstSpan,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_true,if_false] <;> intro h <;> linarith

theorem opposite44_separate {d X k : ℝ} (hd : 0<d) (hx : X ∈ Ioo (0:ℝ) 1)
    (hk : Real.sin k≠0) (s : Bool) (B : ℝ) :
    ∀ᵐ a ∂volume.restrict (Ioc (0:ℝ) B),
      rayGap d X a s k (endpointLeg d X s k a) ∈ Ioo (0:ℝ) 1 ∧
      rayGap d X a (!s) k (endpointLeg d X (!s) k a) ∈ Ioo (0:ℝ) 1 ∧
      rayPosition d X a s k (endpointLeg d X s k a)≠
        rayPosition d X a (!s) k (endpointLeg d X (!s) k a) := by
  let hits := fun b : ℕ => (b:ℝ)/normalTravel d k
  have h : ∀ᵐ a ∂(volume : Measure ℝ),a ∉ Set.range hits := by
    simpa [ae_iff] using (Set.countable_range hits).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_of_ae h,endpoint_gap_ae hd hk hx s B,
    endpoint_gap_ae hd hk hx (!s) B] with a r u v
  refine ⟨u,v,fun e => ?_⟩
  obtain ⟨b,q⟩ := opposite44_hit hx hk s _ _ e
  exact r ⟨b,(div_eq_iff (normal_travel_pos hd hk).ne').mpr
    (q.symm.trans (mul_comm _ _))⟩

end
end SlabHeat3D.EulerSum
