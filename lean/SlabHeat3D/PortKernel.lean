import SlabHeat3D.PortTest
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : ℝ → ι → κ → ℝ} {W : κ → κ → ℂ} {C r s : ℝ}

theorem port_test_expand (F : ℝ → ι → κ → ℝ) (W : κ → κ → ℂ)
    (r s ξ : ℝ) (x y : ι → ℂ) (t : ℝ) :
    portTest F W r s ξ x y t=cPair (fun i j => portEntry F W r s ξ i j t) x y := by
  have e := pair_expand W x y (fun i o => (F (t+r) i o : ℂ)) (fun j o => (F (t+s) j o : ℂ))
  unfold portTest complexTrace
  rw [e]
  change _=∑ i, ∑ j, x i*portEntry F W r s ξ i j t*y j
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold portEntry
  ring

theorem TraceBound.kernel_test (h : TraceBound F C) (w : PairBound W 1)
    (hr : 0≤r) (hs : 0≤s) (ξ : ℝ) (x y : ι → ℂ) :
    cPair (portKernel F W r s ξ) x y=∫ t in Ioi (0:ℝ), portTest F W r s ξ x y t := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have i (a b) : Integrable (fun t => x a*portEntry F W r s ξ a b t*y b) μ :=
    (((h.entry_bound w hr hs ξ a b).1).const_mul _).mul_const _
  simp only [port_test_expand,cPair,portKernel]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => i a b))]
  apply sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun b _ => i a b)]
  simp only [μ,integral_mul_const,integral_const_mul]

theorem TraceBound.kernel_bound (h : TraceBound F C) (w : PairBound W 1)
    (hr : 0≤r) (hs : 0≤s) (ξ : ℝ) : PairBound (portKernel F W r s ξ) C := by
  intro x y
  rw [h.kernel_test w hr hs]
  exact (norm_integral_le_integral_norm _).trans (h.test_bound w hr hs ξ x y).2

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

/-- Round 3 (18)–(19). Both matrices act on complex site vectors.
The delays are independent, and the frequency is shared. -/
theorem physical_port_bounds (W : BathPort M → BathPort M → ℂ) (w : PairBound W 1)
    {r s l k : ℝ} (hr : 0≤r) (hs' : 0≤s) (hl : 0≤l) (hk : 0≤k) (ξ : ℝ) :
    PairBound (portKernel (sendTrace U) signedPorts r s ξ) (1/(2*ν^2)) ∧
    PairBound (portKernel (receiveTrace U) W l k ξ) (1/2) :=
  ⟨(send_energy hν hg hε hs).kernel_bound (signed_ports_bound M) hr hs' ξ,
   (receive_energy hν hg hε hs).kernel_bound w hl hk ξ⟩

end
end SlabHeat3D
