import SlabHeat3D.PortPair
import SlabHeat3D.HalfLinePair
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def portPhase (ξ t : ℝ) := Complex.exp (((ξ*t : ℝ):ℂ)*Complex.I)

theorem port_phase_unit (ξ t : ℝ) : ‖portPhase ξ t‖=1 := Complex.norm_exp_ofReal_mul_I _

def portTest (F : ℝ → ι → κ → ℝ) (W : κ → κ → ℂ) (r s ξ : ℝ)
    (x y : ι → ℂ) (t : ℝ) :=
  portPhase ξ t*cPair W (complexTrace F x (t+r)) (complexTrace F y (t+s))

def portEntry (F : ℝ → ι → κ → ℝ) (W : κ → κ → ℂ) (r s ξ : ℝ)
    (i j : ι) (t : ℝ) :=
  portPhase ξ t*cPair W (fun o => (F (t+r) i o : ℂ)) (fun o => (F (t+s) j o : ℂ))

def portKernel (F : ℝ → ι → κ → ℝ) (W : κ → κ → ℂ) (r s ξ : ℝ) (i j : ι) :=
  ∫ t in Ioi (0:ℝ), portEntry F W r s ξ i j t

variable {F : ℝ → ι → κ → ℝ} {W : κ → κ → ℂ} {C r s : ℝ}

theorem TraceBound.test_bound (h : TraceBound F C) (w : PairBound W 1)
    (hr : 0≤r) (hs : 0≤s) (ξ : ℝ) (x y : ι → ℂ) :
    IntegrableOn (portTest F W r s ξ x y) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), ‖portTest F W r s ξ x y t‖)≤C*cLength x*cLength y := by
  have c : Continuous (portTest F W r s ξ x y) := by
    unfold portTest portPhase cPair
    apply Continuous.mul (by fun_prop)
    exact continuous_finset_sum _ fun o _ => continuous_finset_sum _ fun p _ =>
      ((h.complex_cont x r o).mul continuous_const).mul (h.complex_cont y s p)
  have a := h.complex_energy x hr
  have b := h.complex_energy y hs
  obtain ⟨i,k⟩ := half_line_pair (h.length_cont x r) (h.length_cont y s)
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) a.1 b.1 c (by
      intro t
      rw [portTest,norm_mul,port_phase_unit,one_mul]
      simpa only [one_mul] using w (complexTrace F x (t+r)) (complexTrace F y (t+s)))
  refine ⟨i,k.trans ((mul_le_mul (Real.sqrt_le_sqrt a.2) (Real.sqrt_le_sqrt b.2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)⟩
  rw [Real.sqrt_mul h.nonneg,Real.sqrt_mul h.nonneg]
  unfold cLength
  calc
    _ = (Real.sqrt C)^2*(Real.sqrt (cMass x)*Real.sqrt (cMass y)) := by ring
    _ = _ := by rw [Real.sq_sqrt h.nonneg,mul_assoc]

theorem TraceBound.entry_bound (h : TraceBound F C) (w : PairBound W 1)
    (hr : 0≤r) (hs : 0≤s) (ξ : ℝ) (i j : ι) :
    IntegrableOn (portEntry F W r s ξ i j) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), ‖portEntry F W r s ξ i j t‖)≤C := by
  classical
  have e (k : ι) (t : ℝ) : complexTrace F (Pi.single k 1) t=fun o => (F t k o : ℂ) := by
    funext o
    simp [complexTrace,Pi.single_apply,ite_mul]
  have a := h.test_bound w hr hs ξ (Pi.single i 1) (Pi.single j 1)
  have eq : portTest F W r s ξ (Pi.single i 1) (Pi.single j 1)=portEntry F W r s ξ i j := by
    funext t
    simp only [portTest,portEntry,e]
  simpa only [single_length,mul_one,eq] using a

end
end SlabHeat3D
