import SlabHeat3D.CoincidentCumulant
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "B" => sym149 K Δ ε
local notation "R" => rem149 Δ
local notation "Rows" => S → J → ℂ
local notation "castM" => (fun T : Root => fun i j => (T i j:ℂ))

def q149 (Y : Rows) (i : S) := fun j : S => Y i (.inl j)

def read149 (L X : Root) (e : ℝ) (Y Z : Rows) (i : S) :=
  ∑ l,returnMomentum Y i l*∑ d,(block149 L X e l d:ℂ)*Z i d

theorem cov149 (l : S) :
    cov44 U l=Sum.elim (fun j => (K⁻¹ l j:ℂ)) 0 := by
  funext d
  cases d with
  | inl j =>
    change (siteMoment H false false j l:ℂ)=(K⁻¹ l j:ℂ)
    rw [green149 p a s,real_green_symmetric (physical_Hartree_posDef p zero_le_one a s) j l]
  | inr j =>
    change (siteMoment H true false j l:ℂ)=0
    have g : siteMoment G true false j l=0 := by
      simpa [siteMoment,siteField,energyChart,mul_comm] using mixed149 (ν:=ν) (ε:=ε) l j
    have h : ((siteMoment G true false j l-siteMoment H true false j l:ℝ):ℂ)=0 :=
      (static44_blocks p a s j l).2.2.1
    simpa [g] using h

/-- The whole coincident block on a differentiated and a contracted
physical row. Keep the orientation of the small, nonsymmetric remainder. -/
theorem read149_split (Y Z : Rows) (i : S) :
    read149 K Δ ε Y Z i=
      cPair (castM B) (returnMomentum Y i) (rowJoin Z (cov44 U) i)+
      cPair (castM R) (returnMomentum Y i) (q149 Z i) := by
  have e (l : S) : rowJoin Z (cov44 U) i l=∑ j,Z i (.inl j)*(K⁻¹ l j:ℂ) := by
    simp [rowJoin,cov149 p a s,Fintype.sum_sum_type]
  unfold read149 cPair
  rw [←sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [Fintype.sum_sum_type,block149,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    Complex.ofReal_zero,zero_mul,sum_const_zero,add_zero,Matrix.add_apply,Matrix.mul_apply,
    Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,add_mul,sum_add_distrib,mul_add,
    e,q149,mul_sum,sum_mul]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by ring

end
end SlabHeat3D.EulerSum
