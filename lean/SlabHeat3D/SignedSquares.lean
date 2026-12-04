import SlabHeat3D.ShearInverse
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Filter

theorem square_sign {a : ℝ} (h : a≠0) : ∃ i : ℝ, i^2=1 ∧ 0 < i*a := by
  rcases lt_or_gt_of_ne h with k|k
  · exact ⟨-1,by norm_num,by simpa using k⟩
  · exact ⟨1,by norm_num,by simpa using k⟩

theorem two_squares {a b c i j : ℝ} (hi : i^2=1) (hj : j^2=1)
    (ha : 0 < i*a) (hc : 0 < j*(c-b^2/a)) (x y : ℝ) :
    a*x^2+2*b*x*y+c*y^2=
      i*((x+b/a*y)*Real.sqrt (i*a))^2+j*(y*Real.sqrt (j*(c-b^2/a)))^2 := by
  have nz : a≠0 := right_ne_zero_of_mul ha.ne'
  rw [mul_pow,Real.sq_sqrt ha.le,mul_pow y,Real.sq_sqrt hc.le]
  have u : i*(i*a)=a := by rw [←mul_assoc,←sq,hi,one_mul]
  have v : j*(j*(c-b^2/a))=c-b^2/a := by rw [←mul_assoc,←sq,hj,one_mul]
  rw [mul_left_comm i,mul_left_comm j,u,v]
  field_simp
  ring

structure FootInverse (b : Control) (F G : AngularPoint → AngularPoint) : Prop where
  forward : ContDiffAt ℝ ⊤ F (b,0)
  backward : ContDiffAt ℝ ⊤ G (b,0)
  origin : F (b,0)=(b,0)
  center : G (b,0)=(b,0)
  left : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), G (F p)=p
  right : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), F (G p)=p
  preserve : ∀ p, (F p).1=p.1 ∧ (F p).2.1=p.2.1

theorem signed_squares {b : Control} {A B C : AngularPoint → ℝ}
    (a : ContDiffAt ℝ ⊤ A (b,0)) (h : ContDiffAt ℝ ⊤ B (b,0))
    (c : ContDiffAt ℝ ⊤ C (b,0)) (na : A (b,0)≠0)
    (det : A (b,0)*C (b,0)≠B (b,0)^2) :
    ∃ i j : ℝ, i^2=1 ∧ j^2=1 ∧ ∃ F G, FootInverse b F G ∧
      ∀ᶠ p in 𝓝 ((b,0) : AngularPoint),
        A p*p.2.2.1^2+2*B p*p.2.2.1*p.2.2.2+C p*p.2.2.2^2=
          i*(F p).2.2.1^2+j*(F p).2.2.2^2 := by
  let D := fun p => C p-B p^2/A p
  have d : ContDiffAt ℝ ⊤ D (b,0) := c.sub ((h.pow 2).div a na)
  have nd : D (b,0)≠0 := by
    intro k
    exact det ((mul_comm _ _).trans ((eq_div_iff na).mp (sub_eq_zero.mp k)))
  obtain ⟨i,hi,pa⟩ := square_sign na
  obtain ⟨j,hj,pd⟩ := square_sign nd
  have s := (contDiffAt_const (c := i)).mul a
  have t := (contDiffAt_const (c := j)).mul d
  obtain ⟨f,e,G,g,o,l,r⟩ := shear_inverse (s.sqrt pa.ne') (h.div a na) (t.sqrt pd.ne')
    (Real.sqrt_pos_of_pos pa).ne' (Real.sqrt_pos_of_pos pd).ne'
  refine ⟨i,j,hi,hj,_,G,⟨f,g,e,o,l,r,fun _ => ⟨rfl,rfl⟩⟩,?_⟩
  filter_upwards [continuousAt_const.eventually_lt s.continuousAt pa,
    continuousAt_const.eventually_lt t.continuousAt pd] with p hp hq
  exact two_squares hi hj hp hq _ _
end Dispersion

end
end SlabHeat3D
