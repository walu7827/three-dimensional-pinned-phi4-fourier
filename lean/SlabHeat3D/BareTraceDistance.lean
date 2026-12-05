import SlabHeat3D.BareWickTrace
import SlabHeat3D.ProductDistance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ

/-- R9 §3. A normalized HS replacement also controls the trace per
site. Both energy coordinates contribute to the diagonal. -/
theorem bare_trace_distance (A B : Sq) :
    ‖perSiteTrace A-perSiteTrace B‖≤Real.sqrt 2*hsDistance A B := by
  have v := slab_volume_pos (n:=n) (M:=M)
  have c : (Fintype.card J:ℝ)=2*slabVolume n M := by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
    push_cast
    ring
  let d := fun i j => A i j-B i j
  have b := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset J) (fun _ => (1:ℝ)) (fun i => ‖d i i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,c] at b
  have h : ∑ i,‖d i i‖^2≤∑ i,cMass (d i) :=
    sum_le_sum fun i _ => single_le_sum (f:=fun j => ‖d i j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [perSiteTrace,perSiteTrace,←sub_div,←sum_sub_distrib,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos v]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (b.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)))) v.le).trans_eq ?_
  change _=Real.sqrt 2*Real.sqrt ((∑ i,cMass (d i))/slabVolume n M)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_div' _ v.le]
  have t := Real.sq_sqrt v.le
  have u := Real.sqrt_pos.mpr v
  field_simp
  rw [t,mul_comm]

theorem bare_wick_distance (D A B : Sq) {C : ℝ} (cp : 0≤C)
    (h : ∀ z,cLength (D *ᵥ z)≤C*cLength z) :
    ‖normalWickPair D A-normalWickPair D B‖≤Real.sqrt 2*(C*hsDistance A B) := by
  have a := (bare_trace_distance (D*A) (D*B)).trans
    (mul_le_mul_of_nonneg_left (hs_distance_left _ _ _ cp h) (Real.sqrt_nonneg _))
  have b := (bare_trace_distance (D*Aᵀ) (D*Bᵀ)).trans
    (mul_le_mul_of_nonneg_left (hs_distance_left _ _ _ cp h) (Real.sqrt_nonneg _))
  rw [hs_distance_transpose] at b
  rw [normal_wick_trace,normal_wick_trace,←mul_sub,add_sub_add_comm,norm_mul]
  norm_num
  have q := (norm_nonneg _).trans a
  linarith [(norm_add_le _ _).trans (add_le_add a b)]

end
end SlabHeat3D
