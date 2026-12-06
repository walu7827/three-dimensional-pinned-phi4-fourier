import SlabHeat3D.BareFrozenBlocks
import SlabHeat3D.BarePairLimit
import SlabHeat3D.BareIntegratedPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "E" => (fun n => SlabCoord (Site n (m n)))
local notation "Sym" => PacketPoint → Matrix Bool Bool ℂ
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem output_reverse (D U Z : SpatialPolynomial) (f : Sym) (x : PacketPoint) (i j : Bool) :
    shiftOutputSymbol D U Z f (reverseWave x) j i=shiftOutputSymbol D U Z f x i j := by
  simp only [shiftOutputSymbol,shift_products_reverse]

private theorem output_limit (hm : Tendsto m atTop atTop) (T : ι → ScalarMode)
    (P : κ → ScalarMode) (X : ℝ) (D U Z : SpatialPolynomial)
    (q : ∀ i j,Continuous (fun z => shiftOutputSymbol D U Z (branchMatrix (scalarPolynomial P)) z i j)) :
    Tendsto (fun n => normalWickPair (n:=n) (M:=m n) (fixedBoard (branchPolynomial T) X)
      (shiftOutput D U Z (fixedBoard (branchPolynomial P) X))) atTop
      (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*barePolarRead
        (shiftOutputSymbol D U Z (branchMatrix (scalarPolynomial P))) true (X,k) ∂waveLaw)) :=
  bare_fixed_wick hm T X (bare_fixed_output_blocks hm D U Z P X)
    (fun _ => bare_output_shift D U Z (fixed_same_shift (branchPolynomial P) X)) q
    (output_reverse D U Z _)

private theorem output_near {ν t : ℝ} (hν : 0<ν) (ht : 0≤t) {f : Sym}
    (c : ∀ i j,Continuous (fun z => f z i j)) (r : ℝ) (rp : 0<r) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ D U Z,NearBare ν δ t D U Z →
      ∀ x : PacketPoint,x.1 ∈ Icc (0:ℝ) 1 → ∀ i j,
        ‖shiftOutputSymbol D U Z f x i j-bareOutputSymbol ν f t x i j‖≤r := by
  have a := bare_output_approx hν t c
  have l := eventually_all.mpr (fun i => eventually_all.mpr fun j => (a i j).close r rp)
  filter_upwards [l] with δ w
  intro D U Z h x hx i j
  rw [norm_sub_rev]
  exact w i j t ⟨ht,le_rfl⟩ D U Z h x hx

private theorem at_time {g : ℝ → PacketPoint → ℂ} (c : Continuous (Function.uncurry g)) (t : ℝ) :
    Continuous (g t) :=
  c.comp ((continuous_const (y:=t)).prodMk continuous_id)

private theorem matrix_limit {ν t X : ℝ} (hν : 0<ν) (ht : 0≤t) (hx : X ∈ Icc (0:ℝ) 1)
    (hm : Tendsto m atTop atTop) (T : ι → ScalarMode) (P : κ → ScalarMode) :
    Tendsto (fun n => normalWickPair (n:=n) (M:=m n) (fixedBoard (branchPolynomial T) X)
      (periodicOutput ν (fixedBoard (branchPolynomial P) X) t)) atTop
      (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*
        bareDiagonal ν (branchMatrix (scalarPolynomial P)) t (X,k) ∂waveLaw)) := by
  let f := branchMatrix (scalarPolynomial P)
  let A := fun n => fixedBoard (n:=n) (M:=m n) (branchPolynomial P) X
  have a := bare_output_approx hν t (bare_branch_cont P)
  have c (i j) : Continuous (fun z => bareOutputSymbol ν f t z i j) :=
    at_time (g:=fun u x => bareOutputSymbol ν f u x i j) (a i j).exactCont t
  let R : ∀ n,Matrix (E n) (E n) ℂ := fun n => periodicOutput ν (A n) t
  apply bare_pair_limit (m:=m) T X R (bareOutputSymbol ν f t) c
  intro r rp
  obtain ⟨K,k,b⟩ := bare_board_bound P X
  have l := output_near hν ht (bare_branch_cont P) r rp
  obtain ⟨δ,⟨d,u,g⟩,w⟩ := ((shift_cost_small ν 1 K rp).and l).exists
  rw [one_mul] at g
  obtain ⟨U,D,v,h⟩ := spatial_inputs hν t d
  obtain ⟨Z,_,z,_⟩ := spatial_inputs hν 0 d
  have q (i j) : Continuous (fun z => shiftOutputSymbol D U Z f z i j) := (a i j).polyCont D U Z
  let B : ∀ n,Matrix (E n) (E n) ℂ := fun n => shiftOutput D U Z (A n)
  let G := shiftOutputSymbol D U Z f
  have s (n) : hsDistance (R n) (B n)≤r :=
    (shift_output_gap (n:=n) (M:=m n) (A:=A n) hν k (b n (m n)) d.le u ht D U Z h v z).trans g.le
  have e (y : SlabWave) (i j : Bool) : ‖G (X,y) i j-bareOutputSymbol ν f t (X,y) i j‖≤r :=
    w D U Z ⟨h,v,z⟩ (X,y) hx i j
  exact ⟨B,G,s,q,e,output_limit hm T P X D U Z q⟩

/-- R9 (77), at fixed position and short time, on polynomial tests and
inputs. The expectation uses the actual two momentum derivatives.
The only size condition here is that the transverse size also diverges. -/
theorem bare_force_limit {ν t X : ℝ} (hν : 0<ν) (ht : 0≤t) (hx : X ∈ Icc (0:ℝ) 1)
    (hm : Tendsto m atTop atTop) (T : ι → ScalarMode) (P : κ → ScalarMode) :
    Tendsto (fun n => (∫ z,bareForceIntegrand ν (scalarPolynomial T) (scalarPolynomial P)
      X t z ∂energyNormal (SlabCoord (Site n (m n))))/(slabVolume n (m n):ℂ)) atTop
      (𝓝 (∫ k : SlabWave,scalarPolynomial T (X,k)*
        bareDiagonal ν (branchMatrix (scalarPolynomial P)) t (X,k) ∂waveLaw)) := by
  have e (n : ℕ) := (bare_finite_pair (n:=n) (M:=m n) hν (scalarPolynomial T) (scalarPolynomial P) X t).2
  simp_rw [e,bare_branch_polynomial]
  exact matrix_limit hν ht hx hm T P

end
end SlabHeat3D
