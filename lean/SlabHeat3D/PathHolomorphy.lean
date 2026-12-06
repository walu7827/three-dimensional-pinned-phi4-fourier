import SlabHeat3D.FourPaths
import SlabHeat3D.FiniteMirrorHolomorphy
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem differentiableAt_wave_tail (V : ℕ → ℂ) {q : ℂ → ℂ} {z : ℂ}
    (hq : DifferentiableAt ℂ q z) (s m : ℕ) :
    DifferentiableAt ℂ (fun w => (waveTail V (q w) s m).1) z ∧
    DifferentiableAt ℂ (fun w => (waveTail V (q w) s m).2) z := by
  induction m with
  | zero => exact ⟨differentiableAt_const _,differentiableAt_const _⟩
  | succ m ih =>
    have d := ((hq.pow 2).mul ih.2).add ((hq.mul (differentiableAt_const (V (s+m)))).mul ih.1)
    exact ⟨ih.1.add d,d⟩

theorem differentiableAt_path (V : ℕ → ℂ) {b q : ℂ → ℂ} {z : ℂ}
    (hb : DifferentiableAt ℂ b z) (hq : DifferentiableAt ℂ q z) (nz : q z≠0)
    {n : ℕ} (i j : Fin (n+1)) (p : ℕ) (a c : Bool)
    (ha : frontA V (b z) (q z) (n/5+1)≠0) :
    DifferentiableAt ℂ (fun w => pathAmplitude V (b w) (q w) i j p a c) z := by
  have qi := hq.inv nz
  have u := differentiableAt_left_transfer (a:=fun w => contrastSymbol V (q w))
    (fun l => (hq.add qi).add (differentiableAt_const (V l))) hb
  have A (s : ℕ) : DifferentiableAt ℂ (fun w => frontA V (b w) (q w) s) z :=
    (hq.pow s).mul ((u (s+1)).sub (hq.mul (u s)))
  have B (s : ℕ) : DifferentiableAt ℂ (fun w => frontB V (b w) (q w) s) z :=
    (qi.pow s).mul ((hq.mul (u s)).sub ((hq.pow 2).mul (u (s+1))))
  have col (l : ℕ) (r : Bool) :
      DifferentiableAt ℂ (fun w => columnFactor V (b w) (q w) (n/5) l r) z := by
    let s := min l (n/5+1)
    cases r
    · exact (A s).mul (differentiableAt_wave_tail V hq s (l-s)).1
    · exact (B s).mul (differentiableAt_wave_tail V qi s (l-s)).1
  let s := n/5+1
  exact (((col (min i.val j.val) a).mul (col (n-max i.val j.val) c)).div
    ((A s).pow 2) (pow_ne_zero 2 ha)).mul ((((B s).div (A s) ha).pow 2).pow p)

end
end SlabHeat3D
