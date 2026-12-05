import SlabHeat3D.SlabPolynomial
import SlabHeat3D.PacketComponents
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)

/-- Exact reduction to one normal vector. The symbol is evaluated at
the limiting frequency, while the translated packet uses the actual grid. -/
theorem mode_packet_error (t : SlabMode) (u : N → ℂ) (b : N) (p : Face M)
    (s : Bool) (k : WaveCircle) (X : ℝ) (y z : WaveCircle) :
    cLength (fun a => packetRow u (modeMatrix t a) ((b,p,s),k)-
      symbolPacket u ((b,p,s),k) (modeSymbol t (X,k,y,z)) a)=
    cLength (fun r : N =>
      t.coeff (rowPosition r)*(modePhase t (gridAngle p.1) (gridAngle p.2)*energyPolar s t.input)*
        normalPacket u b k (r+t.normal)-
      t.coeff X*(fourier t.normal k*(modePhase t y z*energyPolar s t.input))*
        normalPacket u b k r) := by
  rw [←spatial_component_length (p:=p) (j:=t.output)]
  congr 1
  funext a
  rw [packetRow,mode_matrix_action]
  by_cases h : packetMomentum a=t.output
  · simp only [slabPacket,symbolPacket,spatialLift,modeSymbol,h,ite_true,
      (energy_index_read _ _).1,(energy_index_read _ _).2,Prod.fst_add,Prod.snd_add,
      modeStep,ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,modeValue,modePhase]
    rw [transverse_translation]
    ring
  · simp [h,symbolPacket,spatialLift,modeSymbol]

variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {p : ∀ n,Face (m n)} {y z : WaveCircle}

theorem mode_packet_limit (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (s : Bool) (k : WaveCircle) (t : SlabMode) :
    Tendsto (fun n => cLength (fun a =>
      packetRow (wrappedWindow g n) (modeMatrix t a) ((b n,p n,s),k)-
      symbolPacket (wrappedWindow g n) ((b n,p n,s),k) (modeSymbol t (X,k,y,z)) a))
      atTop (𝓝 0) := by
  simp_rw [mode_packet_error]
  have l := ((fourier t.first (T:=2*π)).continuous.continuousAt.tendsto.comp hy)
  have r := ((fourier t.second (T:=2*π)).continuous.continuousAt.tendsto.comp hz)
  exact shifted_coefficient_limit g hg hx hb k t.normal t.continuous
    ((l.mul r).mul_const (energyPolar s t.input))

end
end SlabHeat3D
