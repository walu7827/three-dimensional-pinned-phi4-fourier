import SlabHeat3D.PacketQuantization
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate
open PacketTopology
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)
local notation "Ω" => PacketIndex n M × WaveCircle

private theorem mesh_conjugate {d : ℕ} (j : Fin d) (f : ℝ → ℂ) :
    meshMean j (fun x => conj (f x))=conj (meshMean j f) := by
  simp only [meshMean,intervalIntegral,integral_conj,map_mul,map_natCast,map_sub]

theorem packet_sample_conjugate (g : PacketPoint → ℂ) (z : Ω) :
    packetSample (fun x => conj (g x)) z=conj (packetSample g z) := by
  simp only [packetSample,cubeSample,Function.comp_def,mesh_conjugate]

/-- The conjugate symbol gives the adjoint of the raw matrix. Taking
the transpose-symmetric part therefore already gives the real-preserving
version of R12, also for a complex envelope. -/
theorem packet_hessian_conjugate (u : N → ℂ) (g : PacketPoint → ℂ) (a b : J) :
    packetHessian u (fun x => conj (g x)) a b=conj (packetHessian u g a b) := by
  have e (i j : J) : packetMatrix u (packetSample (fun x => conj (g x))) i j=
      conj (packetMatrix u (packetSample g) j i) := by
    rw [packetMatrix,packetMatrix,packetSynthesis,packetSynthesis,←integral_conj]
    apply integral_congr_ae
    filter_upwards with z
    rw [packet_sample_conjugate,map_mul,map_mul,starRingEnd_self_apply]
    ring
  simp only [packetHessian,packetOdd,packetSym,e,map_div₀,map_add,map_neg,map_ofNat]
  ring

private theorem mesh_combine {d : ℕ} (i : Fin d) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (c : ℂ) :
    meshMean i (fun x => c*f x+g x)=c*meshMean i f+meshMean i g := by
  unfold meshMean
  rw [intervalIntegral.integral_add (f:=fun x => c*f x) ((continuous_const.mul hf).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  ring

private theorem cube_combine {d m : ℕ} (i : Fin d) (j l : Fin m)
    {f g : ℝ × ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (c : ℂ) :
    cubeSample i j l (fun x => c*f x+g x)=c*cubeSample i j l f+cubeSample i j l g := by
  have a (x y : ℝ) := mesh_combine l (by fun_prop : Continuous (fun z => f (x,y,z)))
    (by fun_prop : Continuous (fun z => g (x,y,z))) c
  have b (x : ℝ) := mesh_combine j
    (by fun_prop : Continuous (fun y => meshMean l fun z => f (x,y,z)))
    (by fun_prop : Continuous (fun y => meshMean l fun z => g (x,y,z))) c
  simp only [cubeSample,a,b]
  exact mesh_combine i (by fun_prop) (by fun_prop) c

theorem packet_hessian_linear (u : N → ℂ) {f g : PacketPoint → ℂ} (hf : Continuous f)
    (hg : Continuous g) (c : ℂ) (a b : J) :
    packetHessian u (fun x => c*f x+g x) a b=c*packetHessian u f a b+packetHessian u g a b := by
  have s (z : Ω) : packetSample (fun x => c*f x+g x) z=c*packetSample f z+packetSample g z := by
    have p : Continuous (branchPoint z.1.2.2 z.2) := by
      cases h : z.1.2.2 <;> unfold branchPoint <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
    exact cube_combine _ _ _ (hf.comp p) (hg.comp p) c
  have e (i j : J) : packetMatrix u (packetSample (fun x => c*f x+g x)) i j=
      c*packetMatrix u (packetSample f) i j+packetMatrix u (packetSample g) i j := by
    have p := packet_entry_integrable (packet_mem (packet_sample_cont hf)) u i j
    have q := packet_entry_integrable (packet_mem (packet_sample_cont hg)) u i j
    unfold packetMatrix packetSynthesis
    rw [←integral_const_mul,←integral_add (p.const_mul c) q]
    apply integral_congr_ae
    filter_upwards with z
    rw [s]
    ring
  simp only [packetHessian,packetOdd,packetSym,e]
  ring

end
end SlabHeat3D
