import SlabHeat3D.Slice194Insert
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {l : ℕ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "γ" => gibbs n M ν 1 ε
local notation "X" => ComplexSlots (SlabCoord (Site n M)) (l+1)
local notation "Y" => ComplexSlots (SlabCoord (Site n M)) l
local notation "A" => energyAppellTensor U γ
open Fin.CommRing
open scoped Matrix.Norms.L2Operator
local notation "Pair" => slicePair U γ
local notation "N" => normalizedGram U γ
local notation "T₀" => tailForm (energyDriftMatrix U)
local notation "J₀" => ((l+1:ℕ):ℂ)
local notation "f₀" => (Nat.factorial (l+1):ℂ)

theorem pure_pair194 (H K : Y) :
    (∫ x,conj (A H x)*A K x ∂γ)=
      (l.factorial:ℂ)*∑ t,conj (H t)*act194 N K t := by
  let q := topColumns J l
  have e := (appell_combination_pair p zero_le_one a s q q
    (factorialInput H) (factorialInput K)).2
  rw [factorial_input_evaluation,factorial_input_evaluation] at e
  let T : Y →ₗ[ℂ] Y :=
    { toFun := act194 N
      map_add' := by intros; funext x; simp [act194,mul_add,sum_add_distrib]
      map_smul' := by
        intro c y
        funext x
        simp only [act194,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  exact e.trans (factorial_pair T H K)

theorem slice_entry194 {H K : X} (hk : ∀ σ t,K (slotPerm σ t)=K t) (i r : J) :
    (∫ x,conj (A (headSlices H i) x)*A (headSlices K r) x ∂γ)=
      (l.factorial:ℂ)*(∑ t,conj (headSlices H i t)*tailMain194 p a s K r t)+
      ∑ t,conj (headSlices H i t)*multi194 p a s l true (headSlices K r) t := by
  have nz : (l.factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_pos l).ne'
  rw [pure_pair194 p a s,same_action194 p a s (complex_slice_symmetry hk r),
    mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl; intro t _
  simp only [tailMain194,tailApprox,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem slice_identity194 {H K : X} (hh : ∀ σ t,H (slotPerm σ t)=H t)
    (hk : ∀ σ t,K (slotPerm σ t)=K t) :
    J₀^2*Pair (fun i => A (headSlices H i)) (fun i => A (headSlices K i))-
      f₀*(∑ x,conj (H x)*front194 p a s K x)=
    J₀^2*T₀ (headSlices H) (fun i => multi194 p a s l true (headSlices K i)) := by
  rw [front_pair194 p a s hh hk,Nat.factorial_succ,Nat.cast_mul]
  unfold slicePair tailForm
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro i _
  rw [slice_entry194 p a s hk]
  simp only [←mul_sum]
  ring

end
end SlabHeat3D.EulerSum
