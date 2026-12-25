import SlabHeat3D.M4ReadCut
import SlabHeat3D.M4SymRec
import SlabHeat3D.M4GradedEq
import SlabHeat3D.M4QDiag

/-!
# M4: the reading input of `diag_q` for the recursion tensors

`diag_q` (the second-order diagonal estimate, growing.tex le:gr-identities line 4) reads a
symmetric tensor `x` by `read193 ![u,v] U 0 e ![i,c]`, over all layouts and permutations.
For `x` the complexified `Z_{i,l}(r)` (symmetric by `rec_slab_symm`) these are the M4
zero-time readings (`read193_eq_readML`), bounded by the cut at a time window
(`rec_read_cut`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs

/-- A permutation-invariant real tensor as a complex symmetric tensor. -/
def symOf {d : ℕ} (Z : Ten (SlabCoord (Site n M)) (d+1)) (hZ : ∀ p,permL p Z=Z) :
    symmetricTensors (SlabCoord (Site n M)) (d+1) :=
  symC Z.ofLp (fun p t => by
    have := congrArg (fun X : Ten (SlabCoord (Site n M)) (d+1) => X.ofLp t) (hZ p)
    simpa using this)

theorem symOf_val {d : ℕ} (Z : Ten (SlabCoord (Site n M)) (d+1)) (hZ : ∀ p,permL p Z=Z) :
    (symOf Z hZ).val=cSlots Z.ofLp := rfl

omit [NeZero M] in
theorem perm_optInj (σ : Equiv.Perm I) : OptInj (fun i => some (σ i)) := by
  intro i i' j h h'
  simp only [Option.some.injEq] at h h'
  exact σ.injective (h.trans h'.symm)

/-- **The reading hypothesis of `diag_q` from the M4 zero-time readings.** -/
theorem read193_of_readML {d : ℕ} (Z : Ten (SlabCoord (Site n M)) (d+1)) (hZ : ∀ p,permL p Z=Z) {β : ℝ}
    (h : ∀ (s2 : Fin 2 → Fin (d+1)) (hs2 : Injective s2) (p : Fin 2 → Bool) (τm : Fin 2 → I → Option I),
      (∀ k,OptInj (τm k)) → ‖readML s2 hs2 (rdCol hν hε hs (fun _ => 0) p τm) Z‖ ≤ β)
    {d' : ℕ} (e : MarkLayout (d+1) d') (u v : Equiv.Perm I) (i c : Bool) :
    cLength (EulerSum.read193 ![u,v] U 0 e ![i,c] (symOf Z hZ).val) ≤ β := by
  rw [symOf_val,read193_eq_readML hν hε hs]
  exact h _ _ _ _ fun k => perm_optInj _

/-- **The reading input of `diag_q` for `Z_{i,l}(r)`**: every `read193` reading of the
complexified recursion tensor is at most `A·brk(nT)+physRowConst∫_{r-T}^r‖recSrc‖`. -/
theorem rec_read193 (hn : 0<n) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → (ℤ × ℤ)) {χ : ℝ → ℝ} (hχ : Continuous χ) (S0 : Ten (SlabCoord (Site n M)) 4)
    (hS : ∀ p,permL p S0=S0) (i l : ℕ) (hsc : 0 ≤ sc i) {r T Th A : ℝ} (hT : 0 ≤ T) (hTh : n*T ≤ Th)
    (htw : TwoRd hν hε hs (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l (r-T)) Th A)
    {d' : ℕ} (e : MarkLayout (2*i+3+1) d') (u v : Equiv.Perm I) (ic c : Bool) :
    cLength (EulerSum.read193 ![u,v] U 0 e ![ic,c]
      (symOf (d:=2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)
        (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχ S0 hS i l r)).val) ≤
      A*brk n (n*T)+physRowConst ν*∫ u in (r-T)..r,‖recSrc (n:=n) (M:=M) hν hε hs b0 H sc a τ z χ S0 i l u‖ :=
  read193_of_readML hν hε hs _ _ (fun s2 hs2 p τm hτm =>
    rec_read_cut hν hε hs b0 H sc a τ z χ S0 hn hχ i l hsc hT hTh htw s2 hs2 p τm hτm) e u v ic c

end
end SlabHeat3D
