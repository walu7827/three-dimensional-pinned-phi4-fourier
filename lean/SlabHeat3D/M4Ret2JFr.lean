import SlabHeat3D.M4Ret2Conc

/-!
# M4, le:dir-return second line: the readout of the frozen form is `\mathcal J` of the weight

The diagonal term of `ret2_concrete` at a position `x` is
`\sum_{\vec r}φ_{r_0}(x)φ_{r_1}(x)φ_{r_2}(x)\,\mathrm{jLim}(g_{\vec r})`. By the reading
`g_r(b,y)=g_r(\mathrm{true},\pm y)` (the symmetry `hg`), `JS_retJ3` and the trilinearity
`retJ3_tri`, it is `\frac16\mathcal J(a_x)` of the frozen weight `a_x=\sum_rφ_r(x)g_r(\mathrm{true},\cdot)`
read at `±k` (`jLim_tri`); for the concrete family `a_x=1+τ\sum_i(c_iΩ^2T_{E,i}-d_iΩT_{O,i})`
(`gW_true`), the weight of directional.tex's "convolution of three weighted amplitudes".
-/

namespace SlabHeat3D
open Finset EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem sgnW_read {κ : Type} {g : κ → Bool → SlabWave → ℝ} (hg : ∀ r s k,g r (!s) (-k)=g r s k)
    (r : κ) (b : Bool) (y : SlabWave) : g r b y=g r true (sgnW b y) := by
  cases b
  · have := hg r true (-y); simp only [Bool.not_true,neg_neg] at this; simp [sgnW,this]
  · simp [sgnW]

/-- **Trilinear readout**: `\sum_{\vec r}c_{r_0}c_{r_1}c_{r_2}\mathrm{jLim}(g_{\vec r})=\frac16\mathcal J(\sum_rc_rg_r)`. -/
theorem jLim_tri {ν : ℝ} (p : 0<ν) {κ : Type} [Fintype κ] {g : κ → Bool → SlabWave → ℝ} {G : ℝ}
    (w : ∀ r : Fin 3 → κ,WtOK ν (fun l => g (r l)) G) (hg : ∀ r s k,g r (!s) (-k)=g r s k)
    (c : κ → ℝ) (s : Bool) (k : SlabWave) :
    ∑ r : Fin 3 → κ,c (r 0)*c (r 1)*c (r 2)*jLim ν (fun l => g (r l)) s k=
      (1/6)*retJ (retKernel p) (fun y => ∑ i,c i*g i true y) (if s then k else -k) := by
  have cA : ∀ i,Continuous (g i true) := fun i => (w (fun _ => i)).cont 0 true
  rw [← retJ3_tri (retKernel p) c (fun i => g i true) cA,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [jLim,JS_retJ3 p (w r) (fun l => g (r l) true) (fun l b y => sgnW_read hg (r l) b y)]
  ring

variable {ι : Type}

/-- The frozen weight read on the `true` sheet. -/
theorem gW_true {ν τ t x : ℝ} (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (TE TO : ι → SlabWave → ℝ) (y : SlabWave) :
    ∑ r,phiW τ S c d t r x*gW ν S TE TO r true y=
      1+τ*∑ i ∈ S,(clampF (fun x => c i (t,x)) x*(om ν y^2*TE i y)+
        clampF (fun x => d i (t,x)) x*(-(om ν y*TO i y))) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [phiW,gW,aB,gB,one_mul,mul_one,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,waveSign]
  rw [mul_sum,← Finset.sum_coe_sort S]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

end
end SlabHeat3D
