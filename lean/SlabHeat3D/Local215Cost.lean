import SlabHeat3D.Local215Transport
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

local notation "C" => (energyDriftMatrix W)ᵀ
local notation "V" => slabVolume n M

/-- Apply the physical offset expansion on both marked legs.
The other d legs only pay the Euclidean operator bound. -/
theorem cost215 (P Q : RealPoly211) (t h : ℝ) (σ : Sh) (c : Fin 2 → Bool)
    (e : MarkLayout k d) (x : X) {D : ℝ} (dp : 0≤D)
    (q : ∀ τ b,size193 τ W (t+h) e b x≤D)
    (w : RelativeStep → ℝ) (wp : ∀ u,0≤w u) (ws : Summable w)
    (hw : ∀ b a i u,|weight215 (outside215 W
      (NormedSpace.exp ((ε^2*t) • board211 P Q C))) b a i u|≤w u) :
    let A := NormedSpace.exp (t • drift214 W ε P Q)
    size193 σ W h e c (tensor214 A x)≤‖A‖^d*((2*(∑' u,w u))^2*D) := by
  intro A
  let L := outside215 W (NormedSpace.exp ((ε^2*t) • board211 P Q C))
  let v := fun (r : Fin 2) (u : Bool × RelativeStep) (i : I) =>
    weight215 L (c r) u.1 (σ r i) u.2
  let sh := fun (r : Fin 2) (u : Bool × RelativeStep) =>
    (σ r).trans (shift192 n M u.2)
  let f := fun (r : Fin 2) (u : Bool × RelativeStep) (i : I) =>
    readingRowAt W (t+h) u.1 (sh r u i)
  have y (r : Fin 2) : (fun i j => ∑ z,readingRowAt W h (c r) (σ r i) z*A z j)=
      (fun i j => ∑ u ∈ ((Finset.univ : Finset Bool) ×ˢ steps215 n M),v r u i*f r u i j) := by
    funext i j
    rw [sum_product]
    exact dressed_read215 p a s P Q t h (c r) (σ r i) j
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  have b (u r : Bool × RelativeStep) :
      cLength (pair215 e x (f 0 u) (f 1 r))≤D*Real.sqrt V := by
    let τ := ![sh 0 u,sh 1 r]
    let a₀ := ![u.1,r.1]
    have g := (div_le_iff₀ vp).mp (q τ a₀)
    rw [←pair_read215] at g
    exact g
  have m := pair_mix215 ((Finset.univ : Finset Bool) ×ˢ steps215 n M) (fun u => w u.2) (fun u _ => wp u.2)
    (v 0) (v 1) (f 0) (f 1) e x
    (fun u _ i => hw (c 0) u.1 (σ 0 i) u.2) (fun u _ i => hw (c 1) u.1 (σ 1 i) u.2) (fun u _ r _ => b u r)
  have z : (∑ u ∈ ((Finset.univ : Finset Bool) ×ˢ steps215 n M),w u.2)≤2*(∑' u,w u) := by
    rw [sum_product,Fintype.sum_bool,two_mul]
    exact add_le_add (ws.sum_le_tsum _ (fun i _ => wp i)) (ws.sum_le_tsum _ (fun i _ => wp i))
  have u := transfer215 A W h σ c e x
  dsimp only at u
  rw [y 0,y 1] at u
  apply (div_le_iff₀ vp).mpr
  rw [mul_assoc,mul_assoc]
  refine u.trans (mul_le_mul_of_nonneg_left (m.trans ?_) (by positivity))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun i _ => wp i.2) z 2) (mul_nonneg dp vp.le)

end
end SlabHeat3D.EulerSum
