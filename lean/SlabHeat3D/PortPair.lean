import SlabHeat3D.ComplexTrace
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Bilinear pairing, with no conjugation on either test. The first test
can be conjugated before application to recover the Hermitian convention. -/
def cPair (G : ι → ι → ℂ) (x y : ι → ℂ) := ∑ i, ∑ j, x i*G i j*y j

def PairBound (G : ι → ι → ℂ) (C : ℝ) : Prop :=
  ∀ x y, ‖cPair G x y‖≤C*cLength x*cLength y

theorem PairBound.entry {G : ι → ι → ℂ} {C : ℝ} (h : PairBound G C) (i j : ι) :
    ‖G i j‖≤C := by
  classical
  have a := h (Pi.single i 1) (Pi.single j 1)
  rw [single_length,single_length,mul_one,mul_one] at a
  simpa [cPair,Pi.single_apply,ite_mul,mul_ite] using a

theorem PairBound.real {G : ι → ι → ℂ} {C : ℝ} (h : PairBound G C) (x y : ι → ℝ) :
    ‖cPair G (fun i => (x i : ℂ)) (fun i => (y i : ℂ))‖≤C*legLength x*legLength y := by
  simpa only [real_length] using h (fun i => (x i : ℂ)) (fun i => (y i : ℂ))

theorem pair_expand (G : κ → κ → ℂ) (x y : ι → ℂ) (A B : ι → κ → ℂ) :
    cPair G (fun o => ∑ i, x i*A i o) (fun o => ∑ j, y j*B j o)=
      ∑ i, ∑ j, x i*cPair G (A i) (B j)*y j := by
  unfold cPair
  simp only [Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ o, ∑ p, ∑ i, ∑ j, x i*(A i o*G o p*B j p)*y j := by
      apply sum_congr rfl
      intro o _
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))]

def signedPorts {M : ℕ} (o p : BathPort M) : ℂ :=
  if o=p then (if o.1 then -1 else 1) else 0

theorem signed_ports_pair {M : ℕ} [NeZero M] (x y : BathPort M → ℂ) :
    cPair signedPorts x y=∑ o, x o*(if o.1 then -1 else 1)*y o := by
  simp [cPair,signedPorts,mul_ite,ite_mul]

theorem signed_ports_bound (M : ℕ) [NeZero M] : PairBound (signedPorts (M := M)) 1 := by
  intro x y
  rw [signed_ports_pair,one_mul]
  apply (norm_sum_le _ _).trans
  have k (o : BathPort M) : ‖(if o.1 then -1 else 1 : ℂ)‖=1 := by split <;> simp
  simp only [norm_mul,k,mul_one]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun o => ‖x o‖) (fun o => ‖y o‖)

end
end SlabHeat3D
