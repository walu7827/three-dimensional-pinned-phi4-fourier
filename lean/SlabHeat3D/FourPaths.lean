import SlabHeat3D.TwoWaveContinuation
import SlabHeat3D.WholeSlabMassBound
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

def frontA (V : ℕ → ℂ) (b q : ℂ) := reflectionA q (leftTransfer (contrastSymbol V q) b)
def frontB (V : ℕ → ℂ) (b q : ℂ) := reflectionB q (leftTransfer (contrastSymbol V q) b)

variable {n M : ℕ} [NeZero M]

def pathLength (i j : Fin (n+1)) (p : ℕ) (a c : Bool) :=
  roundTripLength i j p+(if a then 2*min i.val j.val else 0)+(if c then 2*(n-max i.val j.val) else 0)

def pathAmplitude (V : ℕ → ℂ) (b q : ℂ) (i j : Fin (n+1)) (p : ℕ) (a c : Bool) :=
  columnFactor V b q (n/5) (min i.val j.val) a *
    columnFactor V b q (n/5) (n-max i.val j.val) c / (frontA V b q (n/5+1))^2 *
    ((frontB V b q (n/5+1)/frontA V b q (n/5+1))^2)^p

private theorem four_products (q x y A D : ℂ) (l r L : ℕ) (f g : Bool → ℂ)
    (hx : (1-q^2)*x=f false+q^(2*l)*f true)
    (hy : (1-q^2)*y=g false+q^(2*r)*g true) :
    q^L*((1-q^2)^2*x*y/A^2*D)=
      ∑ a : Bool,∑ c : Bool,q^(L+(if a then 2*l else 0)+(if c then 2*r else 0))*
        (f a*g c/A^2*D) := by
  rw [show (1-q^2)^2*x*y=((1-q^2)*x)*((1-q^2)*y) by ring,hx,hy]
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,pow_add,pow_zero]
  ring

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "hg" => (show (0:ℝ)≤1 by norm_num)

theorem physical_contrast_symbol (k : Face M) {z q : ℂ}
    (rel : bulkRelation (slabBulkMass hν hε hs n M k) z q) (r : ℕ) (hr : r≤n) :
    normalCoefficient ν ε (cutoffLayers n M hν hg hε hs (n/5)) k z r=
      contrastSymbol (cutMassContrast hν hε hs n M) q r := by
  have e := bulk_coefficient_difference ν ε (periodicHartreeValue hν hg hε n M hs)
    (cutoffLayers n M hν hg hε hs (n/5)) k z q rel hr
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm ..)

theorem physical_front_values (k : Face M) {z q : ℂ}
    (rel : bulkRelation (slabBulkMass hν hε hs n M k) z q) :
    let V := cutMassContrast hν hε hs n M
    slabFaceA hν hε hs n M k z q=frontA V (1-z) q (n/5+1) ∧
    slabFaceB hν hε hs n M k z q=frontB V (1-z) q (n/5+1) := by
  obtain ⟨h,g⟩ := transfer_prefix_eq (1-z) (s:=n/5+1)
    (fun r hr => physical_contrast_symbol hν hε hs k rel r (by omega))
  simp only [slabFaceA,slabFaceB,frontA,frontB,reflectionA,reflectionB,slabTransfer,h,g,and_self]

/-- Both ends, all observation pairs, including coincident lengths and double roots. -/
theorem physical_four_paths (k : Face M) (i j : Fin (n+1)) (p : ℕ) {z q : ℂ}
    (nz : q≠0) (rel : bulkRelation (slabBulkMass hν hε hs n M k) z q) :
    q^roundTripLength i j p*roundTripCoefficient hν hε hs k i j p z q=
      ∑ a : Bool,∑ c : Bool,q^pathLength i j p a c*
        pathAmplitude (cutMassContrast hν hε hs n M) (1-z) q i j p a c := by
  have col (d : ℕ) (hd : d≤n) := split_scaled_column _ _ (1-z) q nz (n/5) d
    (fun r hr => physical_contrast_symbol hν hε hs k rel r (by omega))
  obtain ⟨ha,hb⟩ := physical_front_values hν hε hs k rel
  simp only [roundTripCoefficient,ha,hb]
  exact four_products q _ _ _ _ _ _ _ _ _ (col (min i.val j.val) (by omega)) (col (n-max i.val j.val) (by omega))

end
end SlabHeat3D
