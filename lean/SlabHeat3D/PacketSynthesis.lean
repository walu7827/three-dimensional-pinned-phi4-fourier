import SlabHeat3D.PacketParseval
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
local notation "μ" => packetMeasure n M
variable {u : Fin (n+1) → ℂ}

variable {f : PacketIndex n M × WaveCircle → ℂ}

omit [NeZero M] in
theorem packet_cauchy {g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ z,f z*g z ∂μ‖≤Real.sqrt (∫ z,‖f z‖^2 ∂μ)*Real.sqrt (∫ z,‖g z‖^2 ∂μ) := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul]
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun z => norm_nonneg (f z))
      (Eventually.of_forall fun z => norm_nonneg (g z))
      (by simpa using hf.norm) (by simpa using hg.norm)

def packetSynthesis (u : N → ℂ) (f : Ω → ℂ) (a : J) :=
  ∫ z,slabPacket u z a*f z ∂μ

theorem packet_synthesis_pair (hf : MemLp f 2 μ) (u : N → ℂ) (x : J → ℂ) :
    (∑ a,x a*packetSynthesis u f a)=∫ z,packetRow u x z*f z ∂μ := by
  have i (a : J) : Integrable (fun z => slabPacket u z a*f z) μ :=
    (packet_mem (p:=2) (packet_continuous u a)).integrable_mul hf
  simp only [packetSynthesis,packetRow,sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun a _ => (i a).const_mul (x a))]
  simp only [integral_const_mul]

/-- Bessel's inequality for the exact R6 frame, used column by column
in the HS estimate of R12 §5. -/
theorem packet_synthesis_bound (hu : cMass u=1) (hf : MemLp f 2 μ) :
    cMass (packetSynthesis u f)≤∫ z,‖f z‖^2 ∂μ := by
  let y := packetSynthesis u f
  let x := fun a => conj (y a)
  have e : (∑ a,x a*packetSynthesis u f a)=(cMass y:ℂ) := by
    simp only [x,y,Complex.conj_mul',cMass,Complex.ofReal_sum,Complex.ofReal_pow]
  have a := packet_cauchy (packet_mem (packet_row_cont u x)) hf
  have yp : 0≤cLength y := Real.sqrt_nonneg _
  rw [←packet_synthesis_pair hf,e,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (c_mass_nonneg y),packet_parseval hu,
    show cMass x=cMass y by simp [x,cMass],←c_length_sq y,Real.sqrt_sq yp] at a
  have h : 0≤∫ z,‖f z‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rcases yp.eq_or_lt with b|b
  · rw [←c_length_sq y,←b,zero_pow (by decide : 2≠0)]
    exact h
  rw [sq] at a
  have d := le_of_mul_le_mul_left a b
  simpa only [c_length_sq,Real.sq_sqrt h] using pow_le_pow_left₀ b.le d 2

end
end SlabHeat3D
