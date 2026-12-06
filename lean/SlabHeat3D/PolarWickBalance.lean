import SlabHeat3D.PolarPhysicalReturn
import SlabHeat3D.SourceFrequencyBrackets
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

open scoped SchwartzMap
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ
local notation "S" => (fun n => Site n (m n))
local notation "E" => (fun n => SlabCoord (S n))
local notation "Sq" => (fun n => Matrix (E n) (E n) ℂ)
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι : Type} [Fintype ι]

variable {e : ℝ} (p : 0<ν) (he : 0≤e) (s : 3*e<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one he s
local notation "Quad" => J → J → ℂ

local notation "Ph" => Phase n M
local notation "ρ" => referenceGibbs W
local notation "F" => hartreePerturbation (hartreeProfile n M p zero_le_one he s)
local notation "Z" => (fun (a : Fin 2 → J) (x : Ph) => (energyAppell W ρ a x:ℂ))
local notation "D" => energyDriftMatrix W
local notation "P" => truePair (n:=n) (M:=M) ν 1 e

theorem polar_half_drift (U : Matrix I I ℝ) (A : Mat) (a : Fin 2 → J) :
    halfSlots (polarDriftAction (complexStiffness (energyDriftMatrix U)) A) a=
      ∑ h,∑ i,(energyDriftMatrix U i (a h):ℂ)*halfSlots A (Function.update a h i) := by
  simp only [halfSlots,polarDriftAction,add_apply,mul_apply,transpose_apply,complexStiffness,Matrix.map_apply,show ∀ x : ℝ,Complex.ofRealHom x=(x:ℂ) from fun _ => rfl,
    Fin.sum_univ_two,Function.update_self,Function.update_of_ne (by decide : (1:Fin 2)≠0),
    Function.update_of_ne (by decide : (0:Fin 2)≠1),mul_add,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem polar_label_balance (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) (a : Fin 2 → J) :
    let r := sourceRead (n:=n) (M:=M) ν 1 e T ξ
    (∑ h,∑ i,(D (a h) i:ℂ)*r (Z (Function.update a h i)))+
      (e:ℂ)*r (F (Z a))+((ξ:ℂ)*Complex.I)*r (Z a)=
      (portPhase ξ T*P (Z a) T-P (Z a) 0)/(V:ℂ) := by
  have b := source_read_parts p zero_le_one he hn ξ ht
    (phase_polys_growth (wick_label_poly p he s a))
  rw [true_wick_action p he s a,←Fintype.sum_prod_type' (f:=fun h i =>
    (D (a h) i:ℂ) • Z (Function.update a h i))] at b
  let v := fun t : Fin 2 × J => Z (Function.update a t.1 t.2)
  let c := fun t : Fin 2 × J => (D (a t.1) t.2:ℂ)
  have m (t) : v t ∈ phasePolys n M 4 :=
    phase_polys_mono (by decide : 2≤4) (wick_label_poly p he s _)
  have q := hartree_perturbation_degree (hartreeProfile n M p zero_le_one he s)
    (wick_label_poly p he s a)
  have r := oscillatory_reads (M:=M) (k:=4) p he hn ht ξ
  rw [r.add (show (∑ t,c t • v t) ∈ phasePolys n M 4 from
      Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (m t))) (Submodule.smul_mem _ _ q),
    r.scale q,r.sum _ c m,Fintype.sum_prod_type] at b
  exact b

/-- R13 version of (105), directly on the harmonic drift of the test.
There is no coupling factor on either endpoint. The correction uses
the actual Hartree perturbation and the original temperature source. -/
theorem polar_wick_balance (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) (A : Mat) :
    let r := sourceRead (n:=n) (M:=M) ν 1 e T ξ
    let f := fourthWick W A
    r (fourthWick W (polarDriftAction (complexStiffness D) A))=
      (portPhase ξ T*P f T-P f 0)/(V:ℂ)-((ξ:ℂ)*Complex.I)*r f-(e:ℂ)*r (F f) := by
  let r := sourceRead (n:=n) (M:=M) ν 1 e T ξ
  have a := oscillatory_reads (M:=M) (k:=4) p he hn ht ξ
  have b := a.force (k:=2) (hartreeProfile n M p zero_le_one he s)
  have t (u) := wick_read_sum p he s (le_refl 2) (true_reads p he hn u) (halfSlots A)
  have q := wick_read_sum p he s (le_refl 2) b (halfSlots A)
  dsimp only [fourthWick]
  rw [wick_read_sum p he s (by decide : 2≤4) a,t,t,
    wick_read_sum p he s (by decide : 2≤4) a (halfSlots A)]
  have v : r (F (energyAppellTensor W ρ (halfSlots A)))=∑ i,halfSlots A i*r (F (Z i)) := q
  rw [show sourceRead ν 1 e T ξ (F (energyAppellTensor W ρ (halfSlots A)))=_ from v]
  have d := wick_transpose W (halfSlots A) (fun i => r (Z i))
  simp_rw [polar_half_drift W A]
  rw [sum_congr rfl (fun i _ => mul_comm _ (r (Z i))),←d]
  simp only [mul_sum,←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  have h := polar_label_balance p he s hn ht ξ i
  dsimp only at h
  linear_combination (halfSlots A i)*h

end
end SlabHeat3D
