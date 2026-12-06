import SlabHeat3D.Band204Inward
import SlabHeat3D.Band204Local
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option quotPrecheck false
variable {ν η b : ℝ}

local notation "W" => Board204 ν η b
local notation "H" => fun u : W => physicalHartree u.n u.M u.p zero_le_one u.a u.s

/-- Approximate the inverse square root before taking n large. The degree
enlarges the band by a fixed amount, so the momentum recursion applies. -/
theorem strip_limit204 (p : 0<ν) (d : ℕ) :
    Small204 (fun _ : W => band204 d) := by
  rw [small_iff204]
  intro δ hd
  have cp := zero_le_one.trans (forward_cost_one (ν:=ν) (g:=1) zero_le_one)
  let c := forwardCost ν 1*|b|
  have hp : 0<c+1 := by unfold c; positivity
  let e := δ/2/(c+1)
  have ep : 0<e := by unfold e; positivity
  obtain ⟨_,Q,w⟩ := roots192 p ep
  let A := fun u : W => Polynomial.aeval (H u) Q
  have q := (energy204 (ν:=ν) (η:=η) (b:=b) (d+Q.natDegree)).left
    (fun u => up204 (mask204 d*A u)) (1/ν+e)
    (fun u => approx_norm204 u.p u.a u.s d (A u) (w u.n u.M u.a u.s).2.2.2)
  have v := (momentum204 d).add q
  filter_upwards [(small_iff204 _).mp v _ (half_pos hd)] with u h
  apply lt_of_le_of_lt (local_bound204 u.p u.a u.s (A:=A u) (w u.n u.M u.a u.s).2.1 d u.h u.x
    (w u.n u.M u.a u.s).2.2.2)
  rw [←add_halves δ]
  refine add_lt_add_of_lt_of_le h ?_
  calc
    _ ≤ e*forwardCost ν 1*|b| := mul_le_mul_of_nonneg_left
      (u.hx.1.trans (le_abs_self b)) (by positivity)
    _ = e*c := mul_assoc ..
    _ ≤ e*(c+1) := mul_le_mul_of_nonneg_left (by linarith) ep.le
    _ = δ/2 := div_mul_cancel₀ _ hp.ne'

theorem uniform204 (p : 0<ν) (η b : ℝ) (d : ℕ) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop,∀ (M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε)
      (s : 3*ε<ν^4) (k : ℕ) (h : Fin (k+1))
      (x : ComplexSlots (SlabCoord (Site n M)) (k+1)),
      tensorEstimate201 (hartreeEnergyRoot n M p zero_le_one a s) η x b →
        layerSize (leg194 (band204 d) h x)<δ := by
  have z := (small_iff204 _).mp (strip_limit204 (η:=η) (b:=b) p d) δ hd
  filter_upwards [eventually_comap.mp z] with n v
  intro M nz ε a s k h x hx
  exact v ⟨n,M,nz,ε,p,a,s,k,h,x,hx⟩ rfl

end
end SlabHeat3D.EulerSum
