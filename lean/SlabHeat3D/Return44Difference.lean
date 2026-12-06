import SlabHeat3D.Return44Power
import SlabHeat3D.Return44Reflection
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
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U
local notation "G" => gibbs n M ν 1 ε

local notation "R₀" => S → J → ℂ
local notation "Family" => Fin 4 → S → J → ℂ
local notation "Vol" => slabVolume n M
local notation "Tensor" => ComplexSlots J 4

abbrev DifferenceLabels44 := Fin 3 × Fin 4 × Fin 3

/-- Original minus the odd part of the approximation. The second
and third groups carry opposite half weights on the same two edges. -/
def difference44 (R R' : Family) (Q Q' : R₀) (j : DifferenceLabels44) :=
  let v := j.2.1
  let w := j.2.2
  ![approxGraph44 R Q v w 3 (Equiv.refl _),
    approxGraph44 R' Q' v w (-(3/2)) (Equiv.refl _),
    approxGraph44 R' Q' v w (3/2) packetMirror] j.1

theorem difference44_tensor (R R' : Family) (Q Q' : R₀) :
    (∑ j,(difference44 R R' Q Q' j).tensor)=physical44 R Q-odd44 (physical44 R' Q') := by
  funext b
  have f : flip44 b=packetMirror ∘ b := rfl
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  have a (v w) : difference44 R R' Q Q' (0,v,w)=approxGraph44 R Q v w 3 (Equiv.refl _) := rfl
  have d (v w) : difference44 R R' Q Q' (1,v,w)=approxGraph44 R' Q' v w (-(3/2)) (Equiv.refl _) := rfl
  have g (v w) : difference44 R R' Q Q' (2,v,w)=approxGraph44 R' Q' v w (3/2) packetMirror := rfl
  have p : (Equiv.refl J) ∘ b=b := rfl
  simp only [Fintype.sum_prod_type,a,d,g,Pi.add_apply,sum_apply,approx44_tensor,p,
    odd44,physical44,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,f,←mul_sum]
  ring

theorem difference44_bounds {R R' : Family} {Q Q' : R₀} {K e : ℝ}
    (r : ∀ j,RowHSApprox Vol (R j) (R' j) K e) (c : RowHSApprox Vol Q Q' K e)
    (j : DifferenceLabels44) :
    (difference44 R R' Q Q' j).admissible ∧
      (difference44 R R' Q Q' j).Bounded (approx44Cost K) := by
  rcases j with ⟨i,v,w⟩
  fin_cases i
  · exact ⟨approx44_ok _ _ _ _ _ _,approx44_bound c.pos (fun j => (r j).first)
      c.first v w (z:=3) (by norm_num) _⟩
  · exact ⟨approx44_ok _ _ _ _ _ _,approx44_bound c.pos (fun j => (r j).second)
      c.second v w (z:= -(3/2)) (by norm_num) _⟩
  · exact ⟨approx44_ok _ _ _ _ _ _,approx44_bound c.pos (fun j => (r j).second)
      c.second v w (z:=3/2) (by norm_num) _⟩

def approximation44 (W : Root) (R : Family) (Q : R₀) :=
  energyAppellTensor 1 (referenceGibbs W) (odd44 (physical44 R Q))

theorem difference44_read (A : Quad) (t : ℝ) (R : Family) (Q : R₀) :
    diagramSum (fun _ => shape44) (difference44 (native44 U A t) R (cov44 U) Q) U=
      output44 U A t-approximation44 U R Q := by
  have d := sum44_read U 1 (fun j => (difference44 (native44 U A t) R (cov44 U) Q j).tensor)
  rw [difference44_tensor] at d
  funext x
  unfold diagramSum WickDiagram.test
  rw [←congrFun d x,output44,physical44_exact hν he hs,approximation44]
  simp only [energyAppellTensor,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem odd44_test {D : Tensor} (a : ∀ b,D (flip44 b)= -D b) (x : Ph) :
    energyAppellTensor 1 H D (slabReflection x)= -energyAppellTensor 1 H D x := by
  rw [physical44_test_mirror hν he hs]
  simp only [energyAppellTensor,Function.comp_apply,a,mul_neg,sum_neg_distrib]

def harmonicError44 (ν K e : ℝ) :=
  (Nat.factorial 4:ℝ)*((1+1/ν)^4*(180*K^4*e))^2

def trueError44 (ν ε K e : ℝ) :=
  harmonicError44 ν K e+ε*comparison44 ν (approx44Cost K) DifferenceLabels44

/-- R14 after (123). The same approximation pays the harmonic
square error and the O(ε) covariance error from (120). -/
theorem approximation44_power {A : Quad} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) {R : Family} {Q : R₀} {K e : ℝ}
    (r : ∀ j,RowHSApprox Vol (native44 U A t j) (R j) K e)
    (c : RowHSApprox Vol (cov44 U) Q K e) :
    slabPower H (output44 U A t-approximation44 U R Q)≤harmonicError44 ν K e ∧
    slabPower G (output44 U A t-approximation44 U R Q)≤trueError44 ν ε K e := by
  let X := difference44 (native44 U A t) R (cov44 U) Q
  have a := difference44_bounds r c
  have b := slots44_mirror hν he hs odd t
  have o (x) : diagramSum (fun _ => shape44) X U (slabReflection x)=
      -diagramSum (fun _ => shape44) X U x := by
    rw [difference44_read hν he hs]
    simp only [output44,approximation44,Pi.sub_apply,odd44_test hν he hs b,
      odd44_test hν he hs (odd44_flip _)]
    ring
  rw [physical44_exact hν he hs] at b
  have d : (Real.sqrt Vol)⁻¹*cLength (∑ j,(X j).tensor)≤180*K^4*e := by
    rw [difference44_tensor]
    exact (mul_le_mul_of_nonneg_left (odd44_gap b _) (by positivity :
      0≤(Real.sqrt Vol)⁻¹)).trans (physical44_gap r c)
  have p := sum44_harmonic hν he hs X d
  have g := sum44_true hν he hs X (fun j => (a j).1) (fun j => (a j).2) o
  rw [←difference44_read hν he hs]
  exact ⟨p,g.trans (add_le_add_left p _)⟩

/-- The original source in (124) uses the full terminal time even
when the outer integral is restricted to a fixed interval. -/
theorem approximation44_source {A : Quad} (odd : ∀ i j,A (packetMirror i) (packetMirror j)= -A i j)
    (t : ℝ) {R : Family} {Q : R₀} {K e : ℝ}
    (r : ∀ j,RowHSApprox Vol (native44 U A t j) (R j) K e)
    (c : RowHSApprox Vol (cov44 U) Q K e) (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) :
    ‖sourceRead ν 1 ε T ξ (output44 U A t)-sourceRead ν 1 ε T ξ (approximation44 U R Q)‖≤
      Real.sqrt (T/((n:ℝ)+1))*Real.sqrt (trueError44 ν ε K e) := by
  have a : output44 U A t ∈ phasePolys n M 4 := wick_tensor_mem _ _ _
  have b : approximation44 U R Q ∈ phasePolys n M 4 := wick_tensor_mem _ _ _
  have d := Submodule.sub_mem _ a b
  have m := temperate_complex_mem hν zero_le_one he (phase_polys_growth d)
  have g := (oscillatory_reads hν he hn ht ξ).add d b
  rw [sub_add_cancel] at g
  rw [g,add_sub_cancel_right]
  exact (source_read_bound hν zero_le_one he hn ξ ht m).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (approximation44_power hν he hs odd t r c).2) (Real.sqrt_nonneg _))

end
end SlabHeat3D.EulerSum
