import SlabHeat3D.MeanSectionCurrent
import Mathlib.Analysis.Convex.Mul
/-! Strong convexity of the original pinning and kinetic energy, with the
Euclidean site sum required by the storage variance inequality. -/
namespace SlabHeat3D
open Set
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

def phaseSquareDistance (ν : ℝ) (x y : Phase n M) :=
  (∑ i,(x.2 i-y.2 i)^2)+ν^2*∑ i,(x.1 i-y.1 i)^2

/-- The original Hamiltonian satisfies the Euclidean strong-convexity
inequality with explicit pinning and kinetic constants, independent of the
slab dimensions. No variance inequality is assumed. -/
theorem physical_energy_strong_convexity (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε)
    (x y : Phase n M) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    energy ν g ε (s • x+(1-s) • y)+s*(1-s)/2*phaseSquareDistance ν x y ≤
      s*energy ν g ε x+(1-s)*energy ν g ε y := by
  let r := 1-s
  have hr : 0≤r := sub_nonneg.mpr hs.2
  have hsr : s+r=1 := by dsimp [r]; ring
  let z := s • x+r • y
  have sqid (a b : ℝ) : (s*a+r*b)^2+s*r*(a-b)^2=s*a^2+r*b^2 := by dsimp [r]; ring
  have four (a b : ℝ) : (s*a+r*b)^4≤s*a^4+r*b^4 :=
    (show Even (4:ℕ) by decide).convexOn_pow.2 (Set.mem_univ a) (Set.mem_univ b) hs.1 hr hsr
  have hkin (i : Site n M) : (z.2 i)^2/2+s*r/2*(x.2 i-y.2 i)^2≤s*(x.2 i^2/2)+r*(y.2 i^2/2) := by
    change (s*x.2 i+r*y.2 i)^2/2+_≤_; linarith only [sqid (x.2 i) (y.2 i)]
  let pin := fun q : ℝ => ν^2*q^2/2+ε*q^4/4
  have hpin (i : Site n M) : pin (z.1 i)+(s*r/2*ν^2)*(x.1 i-y.1 i)^2≤s*pin (x.1 i)+r*pin (y.1 i) := by
    let a := x.1 i; let b := y.1 i
    change pin (s*a+r*b)+_≤s*pin a+r*pin b
    dsimp only [pin]; change _+(s*r/2*ν^2)*(a-b)^2≤_
    nlinarith only [congrArg (fun v => ν^2*v) (sqid a b),mul_le_mul_of_nonneg_left (four a b) hε]
  let E := fun (v : Phase n M) (i j : Site n M) => (v.1 j-v.1 i)^2
  have hedge (i j : Site n M) : E z i j≤s*E x i j+r*E y i j := by
    have eq : z.1 j-z.1 i=s*(x.1 j-x.1 i)+r*(y.1 j-y.1 i) := by change (s*_+r*_)-(s*_+r*_)=_; ring
    unfold E; rw [eq]
    linarith only [sqid (x.1 j-x.1 i) (y.1 j-y.1 i),mul_nonneg (mul_nonneg hs.1 hr) (sq_nonneg ((x.1 j-x.1 i)-(y.1 j-y.1 i)))]
  let B := fun (v : Phase n M) => (∑ k : Fin n,∑ f : Face M,E v (k.castSucc,f) (k.succ,f))+
    ∑ i : Site n M,(E v i (i.1,shiftY i.2)+E v i (i.1,shiftZ i.2))
  have hB : B z≤s*B x+r*B y := by
    have hn := Finset.sum_le_sum (s:=Finset.univ) (fun (k : Fin n) _ => Finset.sum_le_sum (s:=Finset.univ) (fun f _ => hedge (k.castSucc,f) (k.succ,f)))
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Site n M) _ => add_le_add (hedge i (i.1,shiftY i.2)) (hedge i (i.1,shiftZ i.2)))
    dsimp only [B]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,mul_add] at hn ht ⊢
    linarith only [hn,ht]
  have hk := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hkin i)
  have hp := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpin i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hk hp
  change ((∑ i,z.2 i^2/2)+((∑ i,pin (z.1 i))+g/2*B z))+
    s*r/2*((∑ i,(x.2 i-y.2 i)^2)+ν^2*∑ i,(x.1 i-y.1 i)^2) ≤
    s*((∑ i,x.2 i^2/2)+((∑ i,pin (x.1 i))+g/2*B x))+r*((∑ i,y.2 i^2/2)+((∑ i,pin (y.1 i))+g/2*B y))
  linarith only [hk,hp,mul_le_mul_of_nonneg_left hB (by positivity : 0≤g/2)]

/-- A linear tilt of any one physical displacement preserves the same curvature. -/
theorem tilted_energy_strong_convexity (ν : ℝ) {g ε : ℝ} (hg : 0≤g) (hε : 0≤ε)
    (i : Site n M) (a : ℝ) (x y : Phase n M) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let H := fun z : Phase n M => energy ν g ε z-a*z.1 i
    H (s • x+(1-s) • y)+s*(1-s)/2*phaseSquareDistance ν x y≤s*H x+(1-s)*H y := by
  have h := physical_energy_strong_convexity ν hg hε x y hs
  dsimp only
  change (energy ν g ε (s • x+(1-s) • y)-a*(s*x.1 i+(1-s)*y.1 i))+_≤_
  linarith only [h]
end
end SlabHeat3D
