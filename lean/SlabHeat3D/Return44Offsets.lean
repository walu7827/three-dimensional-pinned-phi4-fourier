import SlabHeat3D.Return44Inputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "SiteRows" => fun n => Iₙ n → Jₙ n → ℂ
local notation "FourRows" => fun n => Fin 4 → SiteRows n

def amp44 (t : RowTerm) (i : S) :=
  t.weight n*fourier t.freq (unitAngle (rowPosition i.1))

def leg44 (d : RelativeStep) (c : Bool) (i : S) (b : J) : ℂ :=
  if energyIndex c (i+wrapStep n M d)=b then 1 else 0

abbrev Open44 := Bool × RowTerm

theorem open44_rows {A : ∀ n,SiteRows n} {f : PacketPoint → Bool → ℂ}
    (h : HasShortRows A f) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Open44),∀ n i b,
      A n i b=∑ j,amp44 (t j).2 i*leg44 (t j).2.step (t j).1 i b := by
  unfold HasShortRows HasRows at h
  choose κ k T e _ using h
  letI := k
  refine ⟨Sigma κ,inferInstance,fun j => (j.1,T j.1 j.2),?_⟩
  intro n i b
  rw [Fintype.sum_sigma,Fintype.sum_bool]
  cases b with
  | inl l =>
    have u := e false n i l
    simpa [amp44,leg44,energyIndex,rowEntry,mul_ite,eq_comm] using u
  | inr l =>
    have u := e true n i l
    simpa [amp44,leg44,energyIndex,rowEntry,mul_ite,eq_comm] using u

/-- Both edges meet the very same l, including coincidences modulo the
finite slab. The matched entry includes the sum over the contracted leg. -/
theorem edge44_rows {R : ∀ n,FourRows n} {Q : ∀ n,SiteRows n}
    (hm : Tendsto m atTop atTop) (h : shifts44 R Q) (v : Fin 4) (w : Fin 3) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → RowTerm),∀ n i l,
      edge44 (R n) (Q n) v w i l=∑ j,rowEntry (t j) i l := by
  obtain ⟨_,p⟩ := h.1 v
  obtain ⟨_,b⟩ := h.1 (pairedTail v w)
  obtain ⟨_,c⟩ := h.2
  obtain ⟨ι,k,t,e,_⟩ := rows_matched hm (p true) (shift_link_rows b c)
  exact ⟨ι,k,t,e⟩

structure Pattern44 where
  edge : RowTerm
  y : Open44
  z : Open44

def Pattern44.step (d : Pattern44) : Fin 4 → RelativeStep :=
  ![d.edge.step,d.edge.step,d.y.2.step,d.z.2.step]

def Pattern44.component (d : Pattern44) : Fin 4 → Bool :=
  ![false,false,d.y.1,d.z.1]

def Pattern44.weight (d : Pattern44) (i : S) :=
  amp44 d.edge i*amp44 d.y.2 i*amp44 d.z.2 i

def Pattern44.atBase (d : Pattern44) (i : S) (b : Fin 4 → J) :=
  d.weight i*∏ j,leg44 (d.step j) (d.component j) i (b j)

theorem collapse44 (d : Pattern44) (i : S) (b : Fin 4 → J) :
    (∑ l,rowEntry d.edge i l*(pos44 l (b 0)*pos44 l (b 1)*
      (amp44 d.y.2 i*leg44 d.y.2.step d.y.1 i (b 2))*
      (amp44 d.z.2 i*leg44 d.z.2.step d.z.1 i (b 3))))=d.atBase i b := by
  rw [Pattern44.atBase,Fin.prod_univ_four]
  simp only [rowEntry,ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,if_true]
  change amp44 d.edge i*(_*_*(_*_)*(_*_))=
    (amp44 d.edge i*amp44 d.y.2 i*amp44 d.z.2 i)*
      (pos44 (i+wrapStep n M d.edge.step) (b 0)*pos44 (i+wrapStep n M d.edge.step) (b 1)*
        leg44 d.y.2.step d.y.1 i (b 2)*leg44 d.z.2.step d.z.1 i (b 3))
  ring

end
end SlabHeat3D.EulerSum
