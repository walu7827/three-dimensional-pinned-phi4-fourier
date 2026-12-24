import SlabHeat3D.M4Ret2Off

/-!
# M4, le:dir-return, second line on one leg: the readout `[\frac16\mathcal J]` and the commutator

directional.tex, proof of le:dir-return. On one leg `Y`, a one-leg matrix `K` within `E_1` (in the
leg norm) of the frozen cut periodic return `∑_{\vec r}φ_{\vec r}\,\mathrm{cut}_3(g_{\vec r})` has
`⟨Y,K_iY⟩=⟨[\frac16\mathcal J]_iY,Y⟩+⟨Y,(∑φ_{\vec r}[J,H_{\vec r}])_iY⟩` up to the diagonal error,
`ζ‖Y‖^2`, a face band and the tail `D(1+T)^{-1/6}‖Y‖^2` (`ret2_sym`). With the leg weights read on
the velocity, `g_r(b,y)=A_r(±y)`, the readout symbol is `\frac16` of the return kernel
`\mathcal J(A_{r_0},A_{r_1},A_{r_2})` at the signed wave (`jLim_retJ3`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

set_option maxHeartbeats 2000000 in
/-- **le:dir-return, second line, one leg.** -/
theorem ret2_sym {ν : ℝ} (p : 0<ν) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → Bool → SlabWave → ℝ) {L G Gw Lg : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) Gw) (hLg : 0 ≤ Lg)
    (hLh : ∀ r b x y,|g r b x-g r b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ r s k,g r (!s) (-k)=g r s k) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ → ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
      ∀ (φ : ι → ℝ → ℝ),(∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) →
      ∀ n ≥ N,∀ M (_ : NeZero M) {Nr : ℕ},2*Nr<n+1 → 2*Nr<M → ∀ (K : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
        {j : ℕ} (i : Fin j) (Y : Ten (SlabCoord (Site n M)) j) {E1 : ℝ},
      ‖legOp (K-∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
        cut3 ν (fun l b => rcw (g (r l) b)) T) i Y‖ ≤ E1 →
      |inner ℝ Y (legOp K i Y)-∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
          (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x) (fun _ s k => jLim ν (fun l => g (r l)) s k)) i Y) Y-
        inner ℝ Y (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
            HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) i Y)| ≤
        ‖Y‖*E1+∑ r : Fin 3 → ι,(1/2)*(T*rate3 ν Gw Lg T Nr)*
          (‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y‖*‖Y‖)+
        (ζ*‖Y‖^2+C*inner ℝ (legOp (faceBand R) i Y) Y)+D*(1+T)^(-(1:ℝ)/6)*‖Y‖^2 := by
  obtain ⟨D,hD0,hD⟩ := ret2_tail p g hG w hg
  refine ⟨D,hD0,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,hC0,hR⟩ := ret2_read p g hL hG w hg T hζ
  refine ⟨R,N,C,hC0,fun φ hφ hφb n hn M _ Nr h1 h2 K j i Y E1 hK => ?_⟩
  have a := ret2_pairC p φ g w hLg hLh hg hT h1 h2 K i Y hK
  have b := hR φ hφ hφb n hn M ‹_› i Y
  have c := hD φ hφb T hT n M ‹_› i Y
  set X1 := inner ℝ Y (legOp K i Y)
  set X2 := ∑ r : Fin 3 → ι,inner ℝ (legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y)
    (legOp (polMat (sampleC (n:=n) (M:=M) fun s k => (1/6)*retSym ν (fun l => g (r l)) T s (-k))) i Y)
  set X3 := ∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M) (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
          (fun _ s k => 1*((1/6)*retSym ν (fun l => g (r l)) T s (-k)).re)) i Y) Y
  set X4 := ∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M) (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
          (fun _ s k => jLim ν (fun l => g (r l)) s k)) i Y) Y
  set X5 := inner ℝ Y (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
            HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) i Y)
  have e : X1-X4-X5=(X1-X2-X5)+(X2-X3)+(X3-X4) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith

/-- With the leg weights read on the velocity, `g_r(b,y)=A_r(±y)`, the readout symbol is `\frac16`
of the return kernel at the signed wave. -/
theorem jLim_retJ3 {ν : ℝ} (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G)
    (A : Fin 3 → SlabWave → ℝ) (ha : ∀ l b y,g l b y=A l (sgnW b y)) (s : Bool) (k : SlabWave) :
    jLim ν g s k=(1/6)*retJ3 (retKernel p) A (sgnW s k) := by
  rw [jLim,JS_retJ3 p w A ha]
  rfl

end
end SlabHeat3D
