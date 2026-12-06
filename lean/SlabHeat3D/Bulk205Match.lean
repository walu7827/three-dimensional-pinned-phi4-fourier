import SlabHeat3D.Bulk205Product
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {ι κ τ : Type} {d : ι → ℕ} {e : κ → ℕ} {f : τ → ℕ} {r s : ℕ}

/-- The part of finite propagation needed for the two faces. The depth
may change by at most r, and entries agree beyond the r-band at either
end of the matrix entry. This allows normal wrap on the periodic side. -/
structure Match205 (d : ι → ℕ) (e : κ → ℕ) (r : ℕ) (A B : Matrix ι κ ℝ) : Prop where
  far : ∀ i j, d i+r<e j ∨ e j+r<d i → A i j=0 ∧ B i j=0
  same : ∀ i j, r<d i ∨ r<e j → A i j=B i j

variable {A B F G : Matrix ι κ ℝ}

theorem Match205.tr (h : Match205 d e r A B) : Match205 e d r Aᵀ Bᵀ :=
  ⟨fun i j q => h.far j i q.symm,fun i j q => h.same j i q.symm⟩

theorem Match205.scale (h : Match205 d e r A B) (c : ℝ) :
    Match205 d e r (c • A) (c • B) := by
  constructor
  · intro i j q
    simp [(h.far i j q).1,(h.far i j q).2]
  · intro i j q
    simp [h.same i j q]

theorem Match205.add (h : Match205 d e r A B) (g : Match205 d e s F G) :
    Match205 d e (r+s) (A+F) (B+G) := by
  constructor
  · intro i j q
    obtain ⟨a,b⟩ := h.far i j (by omega)
    obtain ⟨c,l⟩ := g.far i j (by omega)
    simp [a,b,c,l]
  · intro i j q
    simp [h.same i j (by omega),g.same i j (by omega)]

theorem Match205.had (h : Match205 d e r A B) (g : Match205 d e s F G) :
    Match205 d e (r+s) (A ⊙ F) (B ⊙ G) := by
  constructor
  · intro i j q
    obtain ⟨a,b⟩ := h.far i j (by omega)
    simp [hadamard_apply,a,b]
  · intro i j q
    simp [hadamard_apply,h.same i j (by omega),g.same i j (by omega)]

theorem Match205.mul [Fintype κ] {U V : Matrix κ τ ℝ}
    (h : Match205 d e r A B) (g : Match205 e f s U V) :
    Match205 d f (r+s) (A*U) (B*V) := by
  have term (i j k) (q : d i+r<e k ∨ e k+r<d i ∨ e k+s<f j ∨ f j+s<e k) :
      A i k*U k j=0 ∧ B i k*V k j=0 := by
    by_cases u : d i+r<e k ∨ e k+r<d i
    · simp [(h.far i k u).1,(h.far i k u).2]
    · obtain ⟨a,b⟩ := g.far k j (by omega)
      simp [a,b]
  constructor
  · intro i j q
    exact ⟨sum_eq_zero fun k _ => (term i j k (by omega)).1,
      sum_eq_zero fun k _ => (term i j k (by omega)).2⟩
  · intro i j q
    apply sum_congr rfl
    intro k _
    by_cases v : d i+r<e k ∨ e k+r<d i ∨ e k+s<f j ∨ f j+s<e k
    · exact (term i j k v).1.trans (term i j k v).2.symm
    · exact congrArg₂ (· * ·) (h.same i k (by omega)) (g.same k j (by omega))

end
end SlabHeat3D.EulerSum
