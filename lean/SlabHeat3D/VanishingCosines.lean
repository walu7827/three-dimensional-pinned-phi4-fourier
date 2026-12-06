import SlabHeat3D.CosineMoments
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

variable {x y z w : ℕ → ℝ} {a b c : ℝ}

theorem two_zero_cosines (e : EnergyJet x y z w) (X : CircleJet x w a)
    (Y : CircleJet y w b) (Z : CircleJet z w c)
    (hx : x 0=0) (hy : y 0=0) (hz : z 0≠0) :
    w 1=0 ∧ x 1=0 ∧ y 1=0 ∧ z 1=0 := by
  obtain ⟨i,p⟩ := X.zero_center hx
  have j := (Y.zero_center hy).1
  have eq : b=a := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one i) (j.trans i.symm)
  subst b
  have z₁ := Z.zero_slope hz p
  have y₁ : y 1= -x 1 := by linarith only [z₁,p,e.eq 1 (by decide) (by decide)]
  suffices h : x 1=0 from ⟨p,h,by rw [y₁,h,neg_zero],z₁⟩
  by_contra h
  have w₂ : w 2≠0 := by
    intro k
    have t := X.two
    rw [hx,k] at t
    linarith only [t,sq_pos_of_ne_zero h]
  have y₂ : y 2= -x 2 := by
    have l := X.three
    have r := Y.three
    rw [hx] at l
    rw [hy,y₁] at r
    apply mul_left_cancel₀ h
    linarith only [l,r]
  have y₃ : y 3= -x 3 := by
    have l := X.four
    have r := Y.four
    rw [hx] at l
    rw [hy,y₁,y₂] at r
    apply mul_left_cancel₀ h
    linarith only [l,r]
  have y₄ : y 4= -x 4 := by
    have l := X.five
    have r := Y.five
    rw [hx] at l
    rw [hy,y₁,y₂,y₃] at r
    apply mul_left_cancel₀ h
    linarith only [l,r]
  have d₂ : w 2= -2*z 2 := by linarith only [y₂,e.eq 2 (by decide) (by decide)]
  have d₄ : w 4= -2*z 4 := by linarith only [y₄,e.eq 4 (by decide) (by decide)]
  have k : z 2≠0 := fun q => w₂ (by rw [d₂,q,mul_zero])
  have c₀ : c=z 0 := by
    have l := Z.two
    rw [z₁,d₂] at l
    apply mul_right_cancel₀ k
    linarith only [l]
  have l := Z.four
  rw [z₁,d₄,c₀] at l
  linarith only [l,sq_pos_of_ne_zero k]

theorem first_zero_cosine (e : EnergyJet x y z w) (X : CircleJet x w a)
    (Y : CircleJet y w b) (Z : CircleJet z w c)
    (hx : x 0=0) (nz : ¬(y 0=0 ∧ z 0=0)) :
    w 1=0 ∧ x 1=0 ∧ y 1=0 ∧ z 1=0 := by
  by_cases hy : y 0=0
  · exact two_zero_cosines e X Y Z hx hy (fun hz => nz ⟨hy,hz⟩)
  by_cases hz : z 0=0
  · obtain ⟨p,i,j,k⟩ := two_zero_cosines e.rotate.rotate Z X Y hz hx hy
    exact ⟨p,j,k,i⟩
  have p := (X.zero_center hx).2
  have i := Y.zero_slope hy p
  have j := Z.zero_slope hz p
  exact ⟨p,by linarith only [p,i,j,e.eq 1 (by decide) (by decide)],i,j⟩

theorem energy_rigidity (e : EnergyJet x y z w) (X : CircleJet x w a)
    (Y : CircleJet y w b) (Z : CircleJet z w c)
    (nz : ¬(x 0=0 ∧ y 0=0 ∧ z 0=0)) :
    w 1=0 ∧ x 1=0 ∧ y 1=0 ∧ z 1=0 := by
  by_cases hx : x 0=0
  · exact first_zero_cosine e X Y Z hx (fun q => nz ⟨hx,q⟩)
  by_cases hy : y 0=0
  · obtain ⟨p,i,j,k⟩ := first_zero_cosine e.swap Y X Z hy (fun q => hx q.1)
    exact ⟨p,j,i,k⟩
  by_cases hz : z 0=0
  · obtain ⟨p,i,j,k⟩ := first_zero_cosine e.rotate.rotate Z X Y hz (fun q => hx q.1)
    exact ⟨p,j,k,i⟩
  have p := regular_energy e X Y Z hx hy hz
  exact ⟨p,X.zero_slope hx p,Y.zero_slope hy p,Z.zero_slope hz p⟩

end Dispersion

end
end SlabHeat3D
