import SlabHeat3D.TransverseImages
namespace SlabHeat3D
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type*} [TopologicalSpace X]

private theorem cont_transfer {a : X → ℕ → ℂ} {b : X → ℂ} {z : X}
    (ha : ∀ j,ContinuousAt (fun v => a v j) z) (hb : ContinuousAt b z) :
    ∀ j,ContinuousAt (fun v => leftTransfer (a v) (b v) j) z
  | 0 => hb
  | 1 => continuousAt_const
  | j+2 => ((ha j).mul (cont_transfer ha hb (j+1))).sub (cont_transfer ha hb j)

private theorem cont_tail (V : ℕ → ℂ) {q : X → ℂ} {z : X}
    (hq : ContinuousAt q z) (s m : ℕ) :
    ContinuousAt (fun w => (waveTail V (q w) s m).1) z ∧
    ContinuousAt (fun w => (waveTail V (q w) s m).2) z := by
  induction m with
  | zero => exact ⟨continuousAt_const,continuousAt_const⟩
  | succ m ih =>
    have d := ((hq.pow 2).mul ih.2).add ((hq.mul (continuousAt_const (y:=V (s+m)))).mul ih.1)
    exact ⟨ih.1.add d,d⟩

theorem continuousAt_path (V : ℕ → ℂ) {b q : X → ℂ} {z : X}
    (hb : ContinuousAt b z) (hq : ContinuousAt q z) (nz : q z≠0)
    {n : ℕ} (i j : Fin (n+1)) (p : ℕ) (a c : Bool)
    (ha : frontA V (b z) (q z) (n/5+1)≠0) :
    ContinuousAt (fun w => pathAmplitude V (b w) (q w) i j p a c) z := by
  have qi := hq.inv₀ nz
  have u := cont_transfer (a:=fun w => contrastSymbol V (q w))
    (fun l => (hq.add qi).add continuousAt_const) hb
  have A (s : ℕ) : ContinuousAt (fun w => frontA V (b w) (q w) s) z :=
    (hq.pow s).mul ((u (s+1)).sub (hq.mul (u s)))
  have B (s : ℕ) : ContinuousAt (fun w => frontB V (b w) (q w) s) z :=
    (qi.pow s).mul ((hq.mul (u s)).sub ((hq.pow 2).mul (u (s+1))))
  have col (l : ℕ) (r : Bool) :
      ContinuousAt (fun w => columnFactor V (b w) (q w) (n/5) l r) z := by
    let s := min l (n/5+1)
    cases r
    · exact (A s).mul (cont_tail V hq s (l-s)).1
    · exact (B s).mul (cont_tail V qi s (l-s)).1
  let s := n/5+1
  exact (((col (min i.val j.val) a).mul (col (n-max i.val j.val) c)).div
    ((A s).pow 2) (pow_ne_zero 2 ha)).mul ((((B s).div (A s) ha).pow 2).pow p)

end
end SlabHeat3D
