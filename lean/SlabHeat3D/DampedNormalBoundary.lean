import SlabHeat3D.NormalModePencil
namespace SlabHeat3D
open Matrix Complex
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ}
local notation "L" => Fin (n+1)

def leftTrace (b : ℂ) (q : L → ℂ) : L → ℂ := Fin.cases (b*q 0) (fun r => q r.castSucc)
def rightTrace (b : ℂ) (q : L → ℂ) : L → ℂ := Fin.lastCases (b*q (Fin.last n)) (fun r => q r.succ)

theorem normal_left_bond_flux (q : L → ℂ) (l : L) :
    (∑ r : Fin n,if r.succ=l then q r.succ-q r.castSucc else 0)=q l-leftTrace 1 q l := by
  induction l using Fin.cases with
  | zero => simp [leftTrace]
  | succ j => simp [leftTrace]

theorem normal_right_bond_flux (q : L → ℂ) (l : L) :
    (∑ r : Fin n,if r.castSucc=l then q r.succ-q r.castSucc else 0)=rightTrace 1 q l-q l := by
  induction l using Fin.lastCases with
  | last => simp [rightTrace]
  | cast j => simp [rightTrace]

theorem normal_free_traces (q : L → ℂ) (l : L) :
    freeNormal q l=2*q l-leftTrace 1 q l-rightTrace 1 q l := by
  rw [freeNormal,Finset.sum_sub_distrib,normal_left_bond_flux,normal_right_bond_flux]; ring

private theorem left_change (z : ℂ) (q : L → ℂ) (l : L) :
    leftTrace (1-z) q l=leftTrace 1 q l-(if l=0 then z*q l else 0) := by
  induction l using Fin.cases with
  | zero => simp [leftTrace]; ring
  | succ j => simp [leftTrace]

private theorem right_change (z : ℂ) (q : L → ℂ) (l : L) :
    rightTrace (1-z) q l=rightTrace 1 q l-(if l=Fin.last n then z*q l else 0) := by
  induction l using Fin.lastCases with
  | last => simp [rightTrace]; ring
  | cast j => simp [rightTrace]

/-- The two ghost values encode both missing springs and actual face friction,
including the two baths on the single-layer slab. Unit spring as in S4. -/
theorem damped_normal_stencil [NeZero M] (ν ε : ℝ) (v : L → ℝ) (k : Face M) (z : ℂ) (q : L → ℂ) (l : L) :
    (wavePencil (normalModeMatrix ν 1 ε v k) normalFriction z *ᵥ q) l=
    (((ν^2+3*ε*v l:ℝ):ℂ)+transverseSymbol k+z^2+2)*q l-
      leftTrace (1-z) q l-rightTrace (1-z) q l := by
  rw [wave_pencil_action,normal_mode_action,normal_free_traces,left_change,right_change]
  unfold normalFriction
  split_ifs <;> push_cast <;> ring

theorem damped_normal_green_jump [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε)
    (v : L → ℝ) (hv : ∀ l,0≤v l) (k : Face M) {z : ℂ} (hz : 0<z.re) (j l : L) :
    let W := wavePencil (normalModeMatrix ν 1 ε v k) normalFriction z
    let G := W⁻¹.col j
    (((ν^2+3*ε*v l:ℝ):ℂ)+transverseSymbol k+z^2+2)*G l-leftTrace (1-z) G l-rightTrace (1-z) G l=
      if l=j then 1 else 0 := by
  intro W G
  have h := (layered_mode_green_matrices (g:=1) hν (by norm_num) hε v hv k hz).2.1
  have b : W *ᵥ G=Pi.single j 1 := by
    dsimp only [G]; rw [←mulVec_single_one,mulVec_mulVec,mul_nonsing_inv W (W.isUnit_iff_isUnit_det.mp h),one_mulVec]
  rw [←damped_normal_stencil]
  have s := congrFun b l
  simpa only [Pi.single_apply,eq_comm] using s

end
end SlabHeat3D
