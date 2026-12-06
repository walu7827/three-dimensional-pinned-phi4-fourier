import SlabHeat3D.ReflectedGreenKernel
import SlabHeat3D.ModeLaplaceReadout
namespace SlabHeat3D
open Matrix Complex
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "L" => Fin (n+1)
local notation "S" => Site n M

/-- Only 0,...,n enter the recurrence. Values beyond the slab are irrelevant. -/
def normalCoefficient (ν ε : ℝ) (v : L → ℝ) (k : Face M) (z : ℂ) (s : ℕ) : ℂ :=
  if h : s≤n then ((ν^2+3*ε*v ⟨s,Nat.lt_succ_of_le h⟩:ℝ):ℂ)+transverseSymbol k+z^2+2 else 0

theorem normal_coefficient_mirror (ν ε : ℝ) (v : L → ℝ) (hm : ∀ l : L,v l.rev=v l)
    (k : Face M) (z : ℂ) {r : ℕ} (hr : r≤n) :
    normalCoefficient ν ε v k z (n-r)=normalCoefficient ν ε v k z r := by
  let l : L := ⟨r,Nat.lt_succ_of_le hr⟩
  have e : (⟨n-r,Nat.lt_succ_of_le (Nat.sub_le n r)⟩ : L)=l.rev := Fin.ext (by simp [l,Fin.val_rev])
  simp only [normalCoefficient,dif_pos hr,dif_pos (Nat.sub_le n r)]
  rw [e,hm]

def reflectedGreenValue (ν ε : ℝ) (v : L → ℝ) (k : Face M) (z : ℂ) (l j : L) : ℂ :=
  let a := normalCoefficient ν ε v k z
  let b := 1-z
  let u := leftTransfer a b
  u (min l.val j.val+1)*u (n-max l.val j.val+1)/transferDenominator a b n

theorem normal_pencil_reflected_green (ν ε : ℝ) (v : L → ℝ) (hm : ∀ l : L,v l.rev=v l)
    (k : Face M) (z : ℂ) (hi : IsUnit (wavePencil (normalModeMatrix ν 1 ε v k) normalFriction z)) :
    let W := wavePencil (normalModeMatrix ν 1 ε v k) normalFriction z
    transferDenominator (normalCoefficient ν ε v k z) (1-z) n≠0 ∧
      ∀ l j : L,W⁻¹ l j=reflectedGreenValue ν ε v k z l j := by
  intro W; let a := normalCoefficient ν ε v k z
  have row (q : L → ℂ) (l : L) : (W *ᵥ q) l=a l.val*q l-leftTrace (1-z) q l-rightTrace (1-z) q l := by
    rw [damped_normal_stencil]
    simp [a,normalCoefficient,Nat.le_of_lt_succ l.isLt]
  obtain ⟨nz,eq⟩ := mirror_green_inverse hi a (1-z) (fun _ h => normal_coefficient_mirror ν ε v hm k z h) row
  refine ⟨nz,?_⟩; intro l j; rw [eq,transfer_cofactor_product]; rfl

theorem physical_cutoff_layers_mirror {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (R : ℕ) (l : L) :
    cutoffLayers n M hν hg hε hs R l.rev=cutoffLayers n M hν hg hε hs R l :=
  physical_cutoff_profile_mirror hν hg hε hs R _ (l,(0:Face M))

theorem physical_cutoff_reflected_resolvent {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (R : ℕ) {z : ℂ} (hz : 0<z.re) (k : Face M) (i : S) (l : L) :
    let hg : (0:ℝ)≤1 := by norm_num
    let v := cutoffLayers n M hν hg hε hs R
    transferDenominator (normalCoefficient ν ε v k 0) 1 n≠0 ∧
    transferDenominator (normalCoefficient ν ε v k z) (1-z) n≠0 ∧
    timeLaplace z (fun t => faceFourier k (fun j => cutoffPositionReading n M hν hg hε hs R t i j) l)=
      (reflectedGreenValue ν ε v k 0 l i.1-reflectedGreenValue ν ε v k z l i.1)/z*faceCharacter k i.2 := by
  intro hg v
  let N := normalModeMatrix ν 1 ε v k
  have hv (l : L) : 0≤v l := cutoff_profile_nonneg
    (fun m => ((physical_hartree_self_consistent hν hg hε hs).1 m).1.le)
    (physical_periodic_hartree_value hν hg hε n M hs).1.le R (l,0)
  have hm : ∀ l : L,v l.rev=v l := physical_cutoff_layers_mirror hν hg hε hs R
  obtain ⟨kin,win,_,_⟩ := layered_mode_green_matrices hν hg hε v hv k hz
  have zero : wavePencil N normalFriction 0=N := by simp [wavePencil]
  have zi : IsUnit (wavePencil N normalFriction 0) := zero.symm ▸ kin
  obtain ⟨d0,s0⟩ := normal_pencil_reflected_green ν ε v hm k 0 zi
  obtain ⟨dz,sz⟩ := normal_pencil_reflected_green ν ε v hm k z win
  refine ⟨by simpa using d0,dz,?_⟩
  have e := physical_cutoff_mode_laplace hν hg hε hs R hz k i l
  change _=(N⁻¹ l i.1-(wavePencil N normalFriction z)⁻¹ l i.1)/z*faceCharacter k i.2 at e
  have static := s0 l i.1
  change (wavePencil N normalFriction 0)⁻¹ l i.1=_ at static
  rw [zero] at static; rw [e,static,sz]

end
end SlabHeat3D
