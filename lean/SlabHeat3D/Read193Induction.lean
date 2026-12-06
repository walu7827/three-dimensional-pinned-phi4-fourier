import SlabHeat3D.Read193Window
import SlabHeat3D.Read193Square
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

variable {d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm (Site n M)

variable {B C : ℝ}

/-- R22 (193) iterated on the genuine windows. The first bound is
uniform in the remaining delay. In the second bound both marks are old
and the extra factor tends to zero even when the delay is zero. -/
theorem labelled193 (hn : 0<n) (hb : 0<B) (hc : 0<C)
    (decay : ∀ t ∈ Icc (0:ℝ) ((B+1)*n),positionMaximum U U⁻¹ t≤C*(1+t)^(-((7:ℝ)/6)))
    (ξ : ℝ) (x : ComplexSlots J 2) (σ : Sh) (c : Fin 2 → Bool)
    (j : ℕ) (hj : 0<j) (t : Path191 j) (e : MarkLayout (layerPred j+1) d)
    (h : ℝ) (hp : 0≤h) (win : elapsed193 B n j+h≤(B+1)*n) :
    let z := Real.sqrt n*size193 σ U h e c (v191 U B ξ x j t)
    let A := cost193 ν C B j*layerSize x
    z≤A*delay193 h ∧ ((∀ r : Fin 2,3≤(e (.inl r)).val) → z≤A*oldFactor193 n) := by
  induction j generalizing d h with
  | zero => omega
  | succ j ih =>
    have card := Fintype.card_congr e
    simp only [Fintype.card_sum,Fintype.card_fin,layerPred] at card
    have eq : d=layerPred j+1 := by omega
    subst d
    let E : MarkLayout (layerPred j+3) (layerPred j+1) := e
    let path : Path191 j × Fin (layerPred j+1) := t
    let y := v191 U B ξ x j path.1
    let r := growingWindows B n
    have unit := window193 hb hn j ξ
    rw [elapsed193_succ] at win
    have wh : r j+h≤(B+1)*n := by
      unfold r
      linarith [unit.2.1]
    have v := step193 p zero_le_one a s σ hn unit.1 hp wh hc decay
      (paper_weight_mem (R:=r) ξ (memLp_const (1:ℂ)) j) unit.2.2.2 y path.2 E c
    have ap := layer_size_nonneg x
    have tp : 0≤threeCost ν C := Real.sqrt_nonneg _
    have fp := fresh_cost_pos (ν:=ν) zero_le_one hc
    have cp := cost193_nonneg hc ν B j
    have dp := delay193_pos hp
    dsimp only
    rw [cost193]
    by_cases hit : touchesNew E
    · refine ⟨(v.1 hit).trans ?_,fun old => False.elim ?_⟩
      · have sz := v191_bound p a s hn hb hc.le decay ξ x j path.1
        refine (mul_le_mul (delay193_integral unit.1.le hp)
          (mul_le_mul_of_nonneg_left sz fp.le)
          (mul_nonneg fp.le (layer_size_nonneg y)) (by positivity)).trans ?_
        apply le_trans _ (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg tp cp)) ap) dp.le)
        exact le_of_eq (by ring)
      · obtain ⟨b,q⟩ := hit
        exact (not_lt_of_ge (old b)) q
    have jp : 0<j := by
      by_contra! z
      have j0 : j=0 := by omega
      obtain ⟨f,_⟩ := match_old_layout E hit
      have k := Fintype.card_congr f
      simp [j0,layerPred] at k
    obtain ⟨f,b⟩ := v.2 hit
    have cf : Continuous (fun u => size193 σ U (u+h) f c y) :=
      (size193_cont σ U f c y).comp (continuous_id.add continuous_const)
    have prev := square193 hn unit.1.le (unit.2.2.1 jp) (mul_nonneg cp ap) hp cf
      (fun _ => div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _))
      (fun u hu => (ih jp path.1 f (u+h) (add_nonneg hu.1 hp)
        (by linarith [hu.2])).1)
    have le : threeCost ν C*cost193 ν C B j≤
        13*freshCost ν 1 C*(threeCost ν C*Real.sqrt (B+1))^j+
          threeCost ν C*cost193 ν C B j := le_add_of_nonneg_left (by positivity)
    have cmp (w : ℝ) (wp : 0≤w) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right le ap) wp
    constructor
    · exact b.trans ((mul_le_mul_of_nonneg_left prev.1 tp).trans
        (by simpa only [mul_assoc] using cmp _ dp.le))
    · intro _
      exact b.trans ((mul_le_mul_of_nonneg_left prev.2 tp).trans
        (by simpa only [mul_assoc] using cmp (oldFactor193 n) (Real.sqrt_nonneg _)))

end
end SlabHeat3D.EulerSum
