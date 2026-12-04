import SlabHeat3D.ReplicaSigns
namespace SlabHeat3D
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

abbrev SlabEdge (n M : ℕ) := (Fin n × Face M) ⊕ (Site n M ⊕ Site n M)

def edgeStart : SlabEdge n M → Site n M
  | .inl (k,b) => (k.castSucc,b)
  | .inr (.inl i) => i
  | .inr (.inr i) => i

def edgeFinish : SlabEdge n M → Site n M
  | .inl (k,b) => (k.succ,b)
  | .inr (.inl i) => (i.1,shiftY i.2)
  | .inr (.inr i) => (i.1,shiftZ i.2)

theorem actual_edge_sum (F : Site n M → Site n M → ℝ) :
    (∑ e : SlabEdge n M,F (edgeStart e) (edgeFinish e))=springSum F := by
  simp [SlabEdge,Fintype.sum_sum_type,Fintype.sum_prod_type,edgeStart,edgeFinish,springSum,Finset.sum_add_distrib]

def edgeDifference (r : Field n M) (e : SlabEdge n M) := r (edgeFinish e)-r (edgeStart e)

private theorem potential_as_edges (ν g ε : ℝ) (q : Field n M) :
    potential ν g ε q=(∑ i,(ν^2*q i^2/2+ε*q i^4/4))+∑ e : SlabEdge n M,g/2*(edgeDifference q e)^2 := by
  simp only [edgeDifference,←Finset.mul_sum]; rw [actual_edge_sum (fun i j => (q j-q i)^2)]; rfl

def replicaPotential (ν g ε : ℝ) (s r : Field n M) : ℝ :=
    (∑ i,((ν^2+3*ε*(s i)^2)*(r i)^2+ε/2*(r i)^4))+∑ e : SlabEdge n M,g*(edgeDifference r e)^2

/-- The exact fixed-midpoint potential of two copies of the original
Gibbs position law, with both free faces and all periodic bonds. -/
theorem original_replica_energy (ν g ε : ℝ) (s r : Field n M) :
    potential ν g ε (s+r)+potential ν g ε (s-r)=2*potential ν g ε s+replicaPotential ν g ε s r := by
  simp only [potential_as_edges,replicaPotential,Pi.add_apply,Pi.sub_apply]
  have p := Finset.sum_congr (s₁:=Finset.univ) (f:=fun i => (ν^2*(s i+r i)^2/2+ε*(s i+r i)^4/4)+(ν^2*(s i-r i)^2/2+ε*(s i-r i)^4/4))
    (g:=fun i => 2*(ν^2*s i^2/2+ε*s i^4/4)+((ν^2+3*ε*s i^2)*r i^2+ε/2*r i^4)) rfl (fun i _ => by ring)
  have b := Finset.sum_congr (s₁:=Finset.univ) (f:=fun e => g/2*(edgeDifference (s+r) e)^2+g/2*(edgeDifference (s-r) e)^2)
    (g:=fun e => 2*(g/2*(edgeDifference s e)^2)+g*(edgeDifference r e)^2) rfl (fun e _ => by simp only [edgeDifference,Pi.add_apply,Pi.sub_apply]; ring)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at p b ⊢
  linarith only [p,b]

def signedField (t : Site n M → ℤˣ) (ρ : Field n M) : Field n M := fun i => replicaSpin t i*ρ i

omit [NeZero M] in
theorem replica_spin_sq (t : Site n M → ℤˣ) (i : Site n M) : (replicaSpin t i)^2=1 := by
  rcases Int.units_eq_one_or (t i) with h|h <;> simp [replicaSpin,h]

/-- The odd pair sign average at fixed midpoint and nonnegative radii,
evaluated in the exact replicated Gibbs weight. -/
theorem original_replica_sign_nonneg (ν ε : ℝ) {g : ℝ} (hg : 0≤g) (s ρ : Field n M)
    (hρ : ∀ i,0≤ρ i) (i j : Site n M) :
    0≤∑ t : Site n M → ℤˣ, (replicaSpin t i*replicaSpin t j)*
      Real.exp (-replicaPotential ν g ε s (signedField t ρ)) := by
  let J := fun e : SlabEdge n M => 2*g*ρ (edgeStart e)*ρ (edgeFinish e)
  let A := (∑ i,((ν^2+3*ε*s i^2)*ρ i^2+ε/2*ρ i^4))+∑ e : SlabEdge n M,g*((ρ (edgeStart e))^2+(ρ (edgeFinish e))^2)
  have hid (t : Site n M → ℤˣ) : -replicaPotential ν g ε s (signedField t ρ)=
      -A+∑ e : SlabEdge n M,J e*(replicaSpin t (edgeStart e)*replicaSpin t (edgeFinish e)) := by
    have hx (i : Site n M) : signedField t ρ i^2=ρ i^2 := by simp [signedField,mul_pow,replica_spin_sq]
    have hy (i : Site n M) : signedField t ρ i^4=ρ i^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hx,←pow_mul]
    have hb := Finset.sum_congr (s₁:=Finset.univ)
      (f:=fun e => g*(edgeDifference (signedField t ρ) e)^2+J e*(replicaSpin t (edgeStart e)*replicaSpin t (edgeFinish e)))
      (g:=fun e => g*((ρ (edgeStart e))^2+(ρ (edgeFinish e))^2)) rfl (fun e _ => by
        simp only [edgeDifference,signedField,J]; ring_nf; simp only [replica_spin_sq,mul_one])
    simp only [Finset.sum_add_distrib] at hb
    dsimp only [A,replicaPotential]
    simp only [hx,hy]; linarith only [hb]
  have h := replica_sign_correlation_nonneg (edgeStart (n:=n) (M:=M)) edgeFinish J
    (fun e => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg) (hρ _)) (hρ _)) i j
  apply le_trans (mul_nonneg (Real.exp_pos (-A)).le h) (le_of_eq ?_)
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
  rw [hid,Real.exp_add]; ring

end
end SlabHeat3D
