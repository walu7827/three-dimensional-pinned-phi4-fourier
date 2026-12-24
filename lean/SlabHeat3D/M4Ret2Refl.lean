import SlabHeat3D.M4DirSymRD

/-!
# M4, le:dir-return second line: the reflection `k↦-k` of the readout

Since `Ω(-k)=Ω(k)`, reflecting the wave in the triple sum is the same as reflecting every leg
weight (`triSum_neg`, `hT_neg`), so `\mathcal J` of the weights `g_l(b,-y)` at `q` is
`\mathcal J` of `g_l(b,y)` at `-q` (`JS_neg`). For weights with `g_l(\bar b,-y)=g_l(b,y)` this
exchanges the two sheets, and the dispersive bound passes to the exchanged weights (`wtOK_swap`).
So the readout at `(s,k)` is `\frac16\mathcal J(a)` at `-sk`, of the weight `a` on the `false`
sheet (`jLim_tri_false`). For the concrete family, `a=1+τb` is then the symbol of eq:dir-S itself,
in the convention of `aB` and `symRD_quant` (both read `b` at `-sk`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000

local notation "Fn" => PacketPoint → ℂ

theorem lc_neg {B F : Fn} (hF : ∀ k,F (0,k)=B (0,-k)) (h : RelativeStep) :
    localCoefficient F 0 h=localCoefficient B 0 (-h) := by
  simp only [localCoefficient]
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [hF,neg_neg,step_argneg]

/-- **The triple sum of reflected functions.** -/
theorem triSum_neg {B C D B' C' D' : Fn} (hB : ∀ k,B' (0,k)=B (0,-k)) (hC : ∀ k,C' (0,k)=C (0,-k))
    (hD : ∀ k,D' (0,k)=D (0,-k)) (q : SlabWave) : triSum B C D (-q)=triSum B' C' D' q := by
  simp only [triSum,lc_neg hB,lc_neg hC,lc_neg hD]
  conv_rhs => rw [← (Equiv.neg RelativeStep).tsum_eq]
  simp only [Equiv.neg_apply,neg_neg,step_argneg]

variable {ν : ℝ}

theorem sAmp_negk (b : Bool) (t : ℝ) (k : SlabWave) : sAmp ν b (t,-k)=sAmp ν b (t,k) := by
  have e : bareFrequency ν (0,-k)=bareFrequency ν (0,k) := om_negk k
  simp only [sAmp,e]

theorem hT_neg (b1 b2 b3 : Bool) (g1 g2 g3 : SlabWave → ℂ) (t : ℝ) (q : SlabWave) :
    hT ν b1 b2 b3 g1 g2 g3 t (-q)=hT ν b1 b2 b3 (fun y => g1 (-y)) (fun y => g2 (-y)) (fun y => g3 (-y)) t q := by
  refine triSum_neg ?_ ?_ ?_ q <;> intro k <;> simp only [slink,sAmp_negk]

theorem LT_neg (b1 b2 b3 : Bool) (g1 g2 g3 : SlabWave → ℂ) (q : SlabWave) :
    LT ν b1 b2 b3 g1 g2 g3 (-q)=LT ν b1 b2 b3 (fun y => g1 (-y)) (fun y => g2 (-y)) (fun y => g3 (-y)) q := by
  have e : bareFrequency ν (0,-q)=bareFrequency ν (0,q) := om_negk q
  simp only [LT,oscT,hT_neg,e]

/-- **Reflection of the readout symbol**: `\mathcal J(g)(-q)=\mathcal J(g(\cdot,-\cdot))(q)`. -/
theorem JS_neg (g : Fin 3 → Bool → SlabWave → ℝ) (q : SlabWave) :
    JS ν g (-q)=JS ν (fun l b y => g l b (-y)) q := by
  simp only [JS,LT_neg]
  rfl

/-- For flip-symmetric weights, the reflection exchanges the sheets. -/
theorem JS_neg_swap {g : Fin 3 → Bool → SlabWave → ℝ} (hg : ∀ l s k,g l (!s) (-k)=g l s k) (q : SlabWave) :
    JS ν g (-q)=JS ν (fun l b => g l (!b)) q := by
  rw [JS_neg]
  congr 1; funext l b y
  have := hg l (!b) y; rw [Bool.not_not] at this; exact this

/-- **The standing assumptions pass to the exchanged weights.** -/
theorem wtOK_swap {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G)
    (hg : ∀ l s k,g l (!s) (-k)=g l s k) : WtOK ν (fun l b => g l (!b)) G := by
  refine ⟨w.nonneg,fun i b => w.cont i _,fun i b k => w.bound i _ k,fun b => ?_⟩
  obtain ⟨C,hC,hd⟩ := w.decay b
  refine ⟨C,hC,fun t ht h => ?_⟩
  have e : ∀ k,slink ν b (rcw (g 2 (!b))) t (0,k)=slink ν b (rcw (g 2 b)) t (0,-k) := by
    intro k
    simp only [slink,rcw,sAmp_negk]
    have := hg 2 (!b) k; rw [Bool.not_not] at this
    rw [← this]
  rw [lc_neg e]
  exact hd t ht (-h)

variable (p : 0<ν)

/-- **Trilinear readout on the `false` sheet**:
`\sum_{\vec r}c_{r_0}c_{r_1}c_{r_2}\mathrm{jLim}(g_{\vec r})(s,k)=\frac16\mathcal J(\sum_rc_rg_r(\mathrm{false},\cdot))(-sk)`. -/
theorem jLim_tri_false {κ : Type} [Fintype κ] {g : κ → Bool → SlabWave → ℝ} {G : ℝ}
    (w : ∀ r : Fin 3 → κ,WtOK ν (fun l => g (r l)) G) (hg : ∀ r s k,g r (!s) (-k)=g r s k)
    (c : κ → ℝ) (s : Bool) (k : SlabWave) :
    ∑ r : Fin 3 → κ,c (r 0)*c (r 1)*c (r 2)*jLim ν (fun l => g (r l)) s k=
      (1/6)*retJ (retKernel p) (fun y => ∑ i,c i*g i false y) (-sgnW s k) := by
  have cA : ∀ i,Continuous (g i false) := fun i => (w (fun _ => i)).cont 0 false
  rw [← retJ3_tri (retKernel p) c (fun i => g i false) cA,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hgr : ∀ l s k,(fun l => g (r l)) l (!s) (-k)=(fun l => g (r l)) l s k := fun l s k => hg (r l) s k
  have e : jLim ν (fun l => g (r l)) s k=(1/6)*(JS ν (fun l b => g (r l) (!b)) (-sgnW s k)).re := by
    rw [jLim,← JS_neg_swap hgr,neg_neg]; rfl
  rw [e,JS_retJ3 p (wtOK_swap (w r) hgr) (fun l => g (r l) false) (fun l b y => ?_)]
  · ring
  · cases b
    · have := hg (r l) true y; simp only [Bool.not_true] at this; simp [sgnW,this]
    · simp [sgnW]

end
end SlabHeat3D.EulerSum

namespace SlabHeat3D
open Finset EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The frozen weight on the `false` sheet is `1+τb` with `b=\sum_i(c_iΩ^2T_{E,i}+d_iΩT_{O,i})`. -/
theorem gW_false {ι : Type} {ν τ t x : ℝ} (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (TE TO : ι → SlabWave → ℝ)
    (y : SlabWave) :
    ∑ r,phiW τ S c d t r x*gW ν S TE TO r false y=
      1+τ*∑ i ∈ S,(clampF (fun x => c i (t,x)) x*(om ν y^2*TE i y)+
        clampF (fun x => d i (t,x)) x*(om ν y*TO i y)) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [phiW,gW,aB,gB,one_mul,mul_one,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,waveSign]
  rw [mul_sum,← Finset.sum_coe_sort S]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

end
end SlabHeat3D
