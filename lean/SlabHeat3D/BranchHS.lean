import SlabHeat3D.PacketOverlapLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]

variable {ι : Type*} [Fintype ι] {a : PacketPoint → ℂ} {P : ι → SlabMode}
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]

theorem packet_symbol_bounded (ha : Continuous a) :
    ∃ G : ℝ,∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ‖a x‖≤G := by
  obtain ⟨G,h⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_univ
    (X:=WaveCircle × WaveCircle × WaveCircle))).exists_bound_of_continuousOn
      ha.continuousOn
  exact ⟨G,fun x hx => h x ⟨hx,Set.mem_univ _⟩⟩

theorem branch_hs_limit (g : 𝓢(ℝ, ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (hm : Tendsto m atTop atTop) (ha : Continuous a)
    (hp : ∀ x,x.1 ∈ Icc (0:ℝ) 1 → slabSymbol P x=branchMatrix a x) :
    matrixSymbolEnergy (branchMatrix a)=2*symbolEnergy a ∧
    Tendsto (fun n => normalizedHSSq (slabQuantize (n:=n) (M:=m n) P))
      atTop (𝓝 (2*symbolEnergy a)) := by
  obtain ⟨i,t⟩ := polynomial_hs_limit g hg hm P
  have e : matrixEnergyDensity (slabSymbol P)=ᵐ[frameLaw] matrixEnergyDensity (branchMatrix a) := by
    filter_upwards [frame_interior] with q h
    simp only [matrixEnergyDensity,hp (framePoint q) (Ioo_subset_Icc_self h.1)]
  have h := branch_matrix_energy ha (i.congr e)
  have u : matrixSymbolEnergy (slabSymbol P)=matrixSymbolEnergy (branchMatrix a) := integral_congr_ae e
  rw [u,h] at t
  exact ⟨h,t⟩

end
end SlabHeat3D
