import SlabHeat3D.Decay226Data
import SlabHeat3D.Decay226Log
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {a c ℓ δ : ℝ} {l K : ℕ}

/-- Before damping starts the logarithmic errors have one total
independent of K and of the chosen polynomial. -/
theorem product226 (l : ℕ) (cp : 0<c) (large : 40*c+1<a) {V : ℝ} (vp : 0≤V) :
    ∃ D : ℝ,0≤D ∧ ∀ (K : ℕ) (N L : ℕ → ℝ), (∀ i,0≤L i) → L 0≤V →
      step226 l K a c N L → ∀ i≤K,L i*((i:ℝ)+1)^10≤D := by
  let A := a/(4*c)
  let d := (l:ℝ)+2
  let R := A*(d+A)
  have ap : 10≤A := (le_div_iff₀ (by positivity : 0<4*c)).mpr (by linarith)
  have dp : 0≤d := by unfold d; positivity
  have rp : 0≤R := by
    have : 0<A := by linarith
    unfold R
    positivity
  refine ⟨V*Real.exp (R*∑' i,square226 i),by positivity,?_⟩
  intro K N L pos init step
  have h (i : ℕ) (hi : i≤K) :
      L i*((i:ℝ)+1)^10≤V*Real.exp (R*∑ q ∈ range i,square226 q) := by
    induction i with
    | zero => simpa using init
    | succ i ih =>
      let t := (i:ℝ)+1
      have tp : 0<t := by unfold t; positivity
      have e : a/(2*(c*degree226 l (i+1)))=A/(t+d) := by
        unfold degree226 A t d
        push_cast
        field_simp
        ring
      have u := (step i).1
      rw [damping214,if_pos hi,add_zero,e] at u
      have y := (le_div_iff₀ (show 0<1+A/(t+d) by
        have : 0<A := by linarith
        positivity)).mp u
      have f := factor226 ap dp tp
      rw [sum_range_succ,mul_add,Real.exp_add,Nat.cast_succ]
      change L (i+1)*(t+1)^10≤_
      refine (mul_le_mul_of_nonneg_left f (pos _)).trans ?_
      calc
        _ = L (i+1)*(1+A/(t+d))*t^10*Real.exp (R*square226 i) := by
          unfold R square226 t
          ring
        _ ≤ V*Real.exp (R*∑ q ∈ range i,square226 q)*Real.exp (R*square226 i) :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right y (pow_nonneg tp.le 10)).trans (ih (by omega)))
            (Real.exp_pos _).le
        _ = _ := mul_assoc ..
  intro i hi
  exact (h i hi).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (square_sum226.sum_le_tsum _ (fun q _ =>
      (square_pos226 q).le)) rp)) vp)

end
end SlabHeat3D.EulerSum
