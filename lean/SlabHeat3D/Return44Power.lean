import SlabHeat3D.Return44ApproxGraph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "G" => gibbs n M ν 1 ε

local notation "Vol" => slabVolume n M
local notation "Tensor" => ComplexSlots J 4

def shape44 : DiagramShape := ⟨4,Fin 2,Fin 2⟩

variable {ι : Type} [Fintype ι] (X : ι → WickDiagram n M (Fin 4) (Fin 2) (Fin 2))

theorem sum44_read (W B : Root) (D : ι → Tensor) :
    energyAppellTensor B (referenceGibbs W) (∑ i,D i)=
      fun x => ∑ i,energyAppellTensor B (referenceGibbs W) (D i) x := by
  funext x
  simp only [energyAppellTensor,sum_apply,mul_sum]
  rw [sum_comm]

/-- The physical tensor is transformed only after the signed sum.
In particular, cancellations between the two graphs are retained. -/
theorem sum44_harmonic {d : ℝ}
    (h : (Real.sqrt Vol)⁻¹*cLength (∑ i,(X i).tensor)≤d) :
    slabPower H (diagramSum (fun _ => shape44) X U)≤
      (Nat.factorial 4:ℝ)*((1+1/ν)^4*d)^2 := by
  let D := ∑ i,(X i).tensor
  let B := ∑ i,((X i).right (complexChart U⁻¹)).tensor
  have e : diagramSum (fun _ => shape44) X U=energyAppellTensor U H B := by
    funext x
    simp only [diagramSum,B,sum44_read,diagram_inverse_chart hν he hs]
  have f : B=fun a => ∑ b,(tensorEntry (chartEntry U⁻¹) b a:ℂ)*D b := by
    funext a
    simp only [B,D,sum_apply,WickDiagram.right_tensor,complexChart,tensorEntry,
      Complex.ofReal_prod,mul_sum]
    rw [sum_comm]
  have p : 0≤(1+1/ν)^4 := by positivity
  have b : cLength B≤(1+1/ν)^4*cLength D := by
    rw [f]
    exact transpose_coeff_bound p (tensor_array_bound _
      (inverse_chart_bound hν zero_le_one he hs) 4) D
  have hq : (Real.sqrt Vol)⁻¹*cLength B≤(1+1/ν)^4*d :=
    (mul_le_mul_of_nonneg_left b (by positivity : 0≤(Real.sqrt Vol)⁻¹)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h p)
  rw [e]
  refine (ordered_wick_power hν he hs B).trans ?_
  have j := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤(Real.sqrt Vol)⁻¹)
    (coeff_nonneg B)) hq 2
  rw [mul_pow,inv_pow,Real.sq_sqrt slab_volume_pos.le,c_length_sq,inv_mul_eq_div] at j
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left j (by positivity)

def comparison44 (ν K : ℝ) (ι : Type) [Fintype ι] :=
  ∑ _ : ι,∑ _ : ι,differenceBound shape44 shape44 ν K

theorem sum44_true {K : ℝ} (a : ∀ i,(X i).admissible) (b : ∀ i,(X i).Bounded K)
    (odd : ∀ x,diagramSum (fun _ => shape44) X U (slabReflection x)=
      -diagramSum (fun _ => shape44) X U x) :
    slabPower G (diagramSum (fun _ => shape44) X U)≤
      slabPower H (diagramSum (fun _ => shape44) X U)+ε*comparison44 ν K ι := by
  let s := fun _ : ι => shape44
  let F := diagramSum s X U
  have t := (sum_two_time_bound hν he hs s X s X (le_refl 0) (le_refl 0) a a b b).2
  have g := sum_transition_growth hν he hs s X (le_refl 0)
  rw [diagram_at_zero hν he hs] at g t
  rw [sub_div,odd_slabPair hν he hs G (.inl rfl) g odd,
    odd_slabPair hν he hs H (.inr rfl) g odd] at t
  rw [←slabPair_self,←slabPair_self,add_comm,←sub_le_iff_le_add]
  exact (norm_sub_norm_le _ _).trans t

end
end SlabHeat3D.EulerSum
