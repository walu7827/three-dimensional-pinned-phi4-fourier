import SlabHeat3D.HSComparison
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

private def negativeMode (t : SlabMode) : SlabMode :=
  {t with coeff := fun x => -t.coeff x,continuous := t.continuous.neg}

private theorem negative_matrix (t : SlabMode) (a b : J) :
    modeMatrix (negativeMode t) a b= -modeMatrix t a b := by
  have e : modeStep (negativeMode t) n M=modeStep t n M := rfl
  rw [modeMatrix,e,modeMatrix]
  simp only [negativeMode]
  split_ifs <;> simp

private theorem negative_symbol (t : SlabMode) (x : PacketPoint) (i j : Bool) :
    modeSymbol (negativeMode t) x i j= -modeSymbol t x i j := by
  have e : modeValue (negativeMode t) x= -modeValue t x := neg_mul _ _
  rw [modeSymbol,e,modeSymbol]
  simp only [negativeMode]
  split_ifs <;> simp

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1) (hm : Tendsto m atTop atTop)
include hg hm

theorem same_symbol_near {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : ι → SlabMode) (Q : κ → SlabMode)
    (h : ∀ x,x.1 ∈ Icc (0:ℝ) 1 → slabSymbol P x=slabSymbol Q x) :
    HSNear (fun n => slabQuantize (n:=n) (M:=m n) P)
      (fun n => slabQuantize (n:=n) (M:=m n) Q) := by
  let D : ι ⊕ κ → SlabMode := Sum.elim P (negativeMode ∘ Q)
  have e : matrixSymbolEnergy (slabSymbol D)=0 := by
    unfold matrixSymbolEnergy
    refine integral_eq_zero_of_ae ?_
    filter_upwards [frame_interior] with q hq
    have a (i j : Bool) : slabSymbol D (framePoint q) i j=
        slabSymbol P (framePoint q) i j-slabSymbol Q (framePoint q) i j := by
      simp [slabSymbol,D,Fintype.sum_sum_type,negative_symbol,sub_eq_add_neg]
    simp only [matrixEnergyDensity,a,h (framePoint q) (Ioo_subset_Icc_self hq.1),sub_self,norm_zero]
    simp
  have t := (polynomial_hs_limit g hg hm D).2
  rw [e] at t
  unfold HSNear
  apply t.congr
  intro n
  congr 1
  funext i j
  simp [slabQuantize,D,Fintype.sum_sum_type,negative_matrix,sub_eq_add_neg]

/-- A phase tending to one can be removed *after* fixing the mode. -/
theorem phase_mode_near (t : SlabMode) {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 1)) :
    HSNear (fun n a b => c n*modeMatrix (n:=n) (M:=m n) t a b)
      (fun n => modeMatrix (n:=n) (M:=m n) t) := by
  have h := (polynomial_hs_limit g hg hm (fun _ : Unit => t)).2
  have l := (((hc.sub_const 1).norm.pow 2).mul h)
  rw [sub_self,norm_zero,zero_pow (by decide : 2≠0),zero_mul] at l
  unfold HSNear
  apply l.congr
  intro n
  rw [←normalized_hs_mul]
  simp only [sub_mul,one_mul,slabQuantize,Fintype.sum_unique]

end
end SlabHeat3D
