import SlabHeat3D.PolarSymbolMass
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable (g : 𝓢(ℝ, ℂ)) {b : ∀ n,Fin (n+1)} {X : ℝ}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)] {p : ∀ n,Face (m n)} {y z : WaveCircle}

/-- Summing the two exact polarization masses identifies the integrand
of the normalized HS average without a dimension loss. -/
theorem packet_symbol_mass_limit (hg : (∫ x,‖g x‖^2)=1) (b : ∀ n,Fin (n+1))
    (p : ∀ n,Face (m n)) (k : WaveCircle) (D : Bool → Bool → ℂ)
    (v : ∀ n,Bool → SlabCoord (Site n (m n)) → ℂ)
    (h : ∀ s,Tendsto (fun n => cLength (v n s-
      symbolPacket (wrappedWindow g n) ((b n,p n,s),k) D)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ s,cMass (v n s)) atTop (𝓝 (∑ i,∑ j,‖D i j‖^2)) := by
  rw [←polar_matrix_energy]
  apply tendsto_finset_sum
  intro s _
  let w := fun n => symbolPacket (wrappedWindow g n) ((b n,p n,s),k) D
  have t : Tendsto (fun n => cLength (v n s)-cLength (w n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => packet_length_difference _ _) (h s)
  let L := ∑ i,‖∑ j,D i j*energyPolar s j‖^2
  have lp : 0≤L := sum_nonneg fun _ _ => sq_nonneg _
  have r : Tendsto (fun n => cLength (w n)) atTop (𝓝 (Real.sqrt L)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [wrapped_unit g hg] with n hn
    exact congrArg Real.sqrt (symbol_packet_mass hn ((b n,p n,s),k) D).symm
  simpa only [sub_add_cancel,zero_add,c_length_sq,Real.sq_sqrt lp] using (t.add r).pow 2

variable {ι : Type*} [Fintype ι]

/-- The polynomial's own squared mass in the frame average of R12 §5. -/
theorem polynomial_packet_mass_limit (hg : (∫ x,‖g x‖^2)=1) (hx : X ∈ Ioo (0:ℝ) 1)
    (hb : Tendsto (fun n : ℕ => ((b n).val:ℝ)/(n:ℝ)) atTop (𝓝 X))
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z))
    (k : WaveCircle) (P : ι → SlabMode) :
    Tendsto (fun n => ∑ s,cMass (fun a =>
      packetRow (wrappedWindow g n) (slabQuantize P a) ((b n,p n,s),k)))
      atTop (𝓝 (∑ i,∑ j,‖slabSymbol P (X,k,y,z) i j‖^2)) :=
  packet_symbol_mass_limit g hg b p k _ _ (fun s => polynomial_packet_limit g hg hx hb hy hz s k P)

end
end SlabHeat3D
