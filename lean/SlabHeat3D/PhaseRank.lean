import SlabHeat3D.PhaseDifferential
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

/-- All order-two minors vanish, expressed on arbitrary pairs of directions. -/
def SmallRank (m : ℝ) (z : RealTriple) : Prop :=
  ∀ u d a b, second m z u a * second m z d b = second m z u b * second m z d a

def Corner (z : RealTriple) : Prop :=
  Real.cos z.1=0 ∧ Real.cos z.2.1=0 ∧ Real.cos z.2.2=0

theorem sin_unit {x : ℝ} (h : Real.cos x=0) : Real.sin x ^ 2=1 := by
  simpa [h] using Real.sin_sq_add_cos_sq x

private theorem minor_algebra {a b c x y z : ℝ}
    (ax : a=0 → x≠0) (by' : b=0 → y≠0) (cz : c=0 → z≠0)
    (ab : (a-x*x)*(b-y*y)=(0-x*y)*(0-y*x))
    (ac : (a-x*x)*(c-z*z)=(0-x*z)*(0-z*x))
    (bc : (b-y*y)*(c-z*z)=(0-y*z)*(0-z*y))
    (aa : (a-x*x)*(0-y*z)=(0-x*z)*(0-y*x))
    (bb : (b-y*y)*(0-x*z)=(0-y*z)*(0-x*y))
    (cc : (c-z*z)*(0-x*y)=(0-z*y)*(0-x*z)) :
    a=0 ∧ b=0 ∧ c=0 := by
  have p : a*b-a*y^2-b*x^2=0 := by linear_combination ab
  have q : a*c-a*z^2-c*x^2=0 := by linear_combination ac
  have s : b*c-b*z^2-c*y^2=0 := by linear_combination bc
  by_cases ha : a=0
  · have hx := ax ha
    simp [ha,hx] at p q
    exact ⟨ha,p,q⟩
  by_cases hb : b=0
  · simp [hb,by' hb,ha] at p
  by_cases hc : c=0
  · simp [hc,cz hc,ha] at q
  have yz : a*(y*z)=0 := by linear_combination -aa
  have xz : b*(x*z)=0 := by linear_combination -bb
  have xy : c*(x*y)=0 := by linear_combination -cc
  simp only [mul_eq_zero,ha,hb,hc,false_or] at yz xz xy
  rcases xy with hx|hy
  · rcases yz with hy|hz
    · simp [hx,hy,ha,hb] at p
    · simp [hx,hz,ha,hc] at q
  · rcases xz with hx|hz
    · simp [hx,hy,ha,hb] at p
    · simp [hy,hz,hb,hc] at s

theorem small_rank_iff {m : ℝ} (hm : 0<m) (z : RealTriple) :
    SmallRank m z ↔ Corner z := by
  have hn := (wave_pos hm z).ne'
  have aux (r : ℝ) (h : Real.cos r=0) : Real.sin r / wave m z ≠ 0 := by
    apply div_ne_zero _ hn
    intro e
    have := sin_unit h
    simp [e] at this
  constructor
  · intro h
    have f (u d a b : RealTriple) :
        (bend z u a-slope m z u*slope m z a)*(bend z d b-slope m z d*slope m z b)=
        (bend z u b-slope m z u*slope m z b)*(bend z d a-slope m z d*slope m z a) := by
      specialize h u d a b
      unfold second at h
      rwa [div_mul_div_comm,div_mul_div_comm,div_left_inj' (mul_ne_zero hn hn)] at h
    let i : RealTriple := (1,0,0)
    let j : RealTriple := (0,1,0)
    let k : RealTriple := (0,0,1)
    refine minor_algebra (aux _) (aux _) (aux _) ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [i,j,k,bend,slope,dot3,sine,mul_one,mul_zero,zero_mul,add_zero,zero_add]
        using f i j i j
    · simpa only [i,j,k,bend,slope,dot3,sine,mul_one,mul_zero,zero_mul,add_zero,zero_add]
        using f i k i k
    · simpa only [i,j,k,bend,slope,dot3,sine,mul_one,mul_zero,zero_mul,add_zero,zero_add]
        using f j k j k
    · simpa only [i,j,k,bend,slope,dot3,sine,mul_one,mul_zero,zero_mul,add_zero,zero_add]
        using f i j i k
    · simpa only [i,j,k,bend,slope,dot3,sine,mul_one,mul_zero,zero_mul,add_zero,zero_add]
        using f j i j k
    · simpa only [i,j,k,bend,slope,dot3,sine,mul_one,mul_zero,zero_mul,add_zero,zero_add]
        using f k i k j
  · rintro ⟨a,b,c⟩ u d p q
    simp only [second,bend,a,b,c,zero_mul,zero_add]
    ring

theorem corner_transverse {m : ℝ} (hm : 0<m) {z : RealTriple} (h : Corner z) :
    second m z (1,0,0) (1,0,0) = -(1 / wave m z ^ 3) ∧
    second m z (1,0,0) (1,0,0) < 0 := by
  have hp := wave_pos hm z
  have e : second m z (1,0,0) (1,0,0) = -(1 / wave m z ^ 3) := by
    simp [second,bend,slope,dot3,sine,h.1]
    field_simp
    nlinarith only [sin_unit h.1]
  rw [e]
  exact ⟨rfl,neg_neg_of_pos (by positivity)⟩

theorem corner_kernel {m : ℝ} (hm : 0<m) {z : RealTriple} (h : Corner z) (u : RealTriple) :
    (∀ d, second m z u d=0) ↔ dot3 (sine z) u=0 := by
  have hn := (wave_pos hm z).ne'
  constructor
  · intro e
    specialize e u
    simpa [second,bend,h.1,h.2.1,h.2.2,slope,hn] using e
  · intro e d
    simp [second,bend,h.1,h.2.1,h.2.2,slope,e]

end Dispersion

end
end SlabHeat3D
