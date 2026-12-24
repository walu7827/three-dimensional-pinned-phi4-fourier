import SlabHeat3D.M4SymbolReal

/-!
# M4, (P1): the multiplier of a trigonometric symbol has a finite-range kernel

directional.tex, (P1): "approximate each wave-number factor uniformly, freeze `x` on normal blocks
… and use the Fourier transform for the frozen diagonal symbol". For a trigonometric wave-number
factor `σ_s(k)=∑_ic_{i,s}e^{ih_i·k}` the periodically sampled multiplier `polMat σ` is
`∑_i(\text{shift by }-h_i)⊗W_i`, `W_i(c,c')=∑_sc_{i,s}e_s(c)\overline{e_s(c')}`: its kernel vanishes off
the finitely many shifts `h_i`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum FiniteMin ProdBasis
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Fin.CommRing

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The lattice step of an integer vector. -/
def stepOf (n M : ℕ) [NeZero M] (h : ℤ × ℤ × ℤ) : Site n M := ((h.1:Fin (n+1)),(h.2.1:ZMod M),(h.2.2:ZMod M))

/-- The component (position `false`, momentum `true`) of a slab coordinate. -/
def jComp (z : J) : Bool := Sum.elim (fun _ => false) (fun _ => true) z

theorem pe_apply (β : SlabGrid n M × Bool) (x : J) :
    pe β x=vc n M*slabChar β.1 (jSite x)*energyPolar β.2 (jComp x) := by
  rcases x with x|x <;> rfl

theorem pw_gwv (h : ℤ × ℤ × ℤ) (k : SlabGrid n M) : pw h (gwv k)=slabChar k (-(stepOf n M h)) := by
  have := slab_char_step (n:=n) (M:=M) k ⟨false,false,h.1,h.2.1,h.2.2,fun _ => 0,continuous_const⟩
  have e : modeStep (⟨false,false,h.1,h.2.1,h.2.2,fun _ => 0,continuous_const⟩ : SlabMode) n M=stepOf n M h := rfl
  rw [e] at this
  rw [this]
  simp only [pw,gwv,modePhase]
  ring

theorem vc_abs : conj (vc n M)*vc n M*(slabVolume n M:ℂ)=1 := by
  rw [vc_sq]
  have h := slab_volume_pos (n:=n) (M:=M)
  have : (slabVolume n M:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [← Complex.ofReal_inv,← Complex.ofReal_mul,inv_mul_cancel₀ h.ne',Complex.ofReal_one]

/-- **The kernel of a character times a polarization weight.** -/
theorem polMatC_char (g : I) (w : Bool → ℂ) (x y : J) :
    polMatC (fun β : SlabGrid n M × Bool => slabChar β.1 g*w β.2) x y=
      if jSite y=jSite x+g then ∑ s,w s*energyPolar s (jComp x)*conj (energyPolar s (jComp y)) else 0 := by
  unfold polMatC
  simp only [pe_apply,map_mul,slab_char_conj]
  rw [Fintype.sum_prod_type]
  have e : ∀ k : SlabGrid n M,∑ s : Bool,slabChar k g*w s*(vc n M*slabChar k (jSite x)*energyPolar s (jComp x))*
      (conj (vc n M)*slabChar k (-jSite y)*conj (energyPolar s (jComp y)))=
      (conj (vc n M)*vc n M)*slabChar k (g+jSite x-jSite y)*
        ∑ s,w s*energyPolar s (jComp x)*conj (energyPolar s (jComp y)) := by
    intro k
    rw [sub_eq_add_neg,slab_char_add,slab_char_add,mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [sum_congr rfl fun k _ => e k,← sum_mul,← mul_sum,slab_char_sum]
  by_cases hg : jSite y=jSite x+g
  · rw [if_pos hg,if_pos (by rw [hg]; abel)]
    rw [vc_abs,one_mul]
  · rw [if_neg hg,if_neg (fun h0 => hg (by
      have : g+jSite x-jSite y=0 := h0
      rw [sub_eq_zero] at this; rw [← this]; abel))]
    simp

/-- A trigonometric wave-number factor with polarization-dependent coefficients. -/
def trigSym {ι : Type} [Fintype ι] (c : ι → Bool → ℂ) (h : ι → ℤ × ℤ × ℤ) (β : SlabGrid n M × Bool) : ℂ :=
  ∑ i,c i β.2*pw (h i) (gwv β.1)

theorem polMatC_add (σ τ : SlabGrid n M × Bool → ℂ) :
    polMatC (fun β => σ β+τ β)=polMatC σ+polMatC τ := by
  ext x y; simp only [polMatC,add_mul,sum_add_distrib,Matrix.add_apply]

theorem polMatC_sum {ι : Type} [Fintype ι] (σ : ι → SlabGrid n M × Bool → ℂ) :
    polMatC (fun β => ∑ i,σ i β)=∑ i,polMatC (σ i) := by
  ext x y; simp only [polMatC,sum_mul,Matrix.sum_apply]; rw [sum_comm]

/-- **The kernel of a trigonometric multiplier**. -/
theorem polMatC_trig {ι : Type} [Fintype ι] (c : ι → Bool → ℂ) (h : ι → ℤ × ℤ × ℤ) (x y : J) :
    polMatC (trigSym (n:=n) (M:=M) c h) x y=∑ i,if jSite y=jSite x-stepOf n M (h i) then
      ∑ s,c i s*energyPolar s (jComp x)*conj (energyPolar s (jComp y)) else 0 := by
  have e : trigSym (n:=n) (M:=M) c h=fun β => ∑ i,slabChar β.1 (-(stepOf n M (h i)))*c i β.2 := by
    funext β; unfold trigSym; refine sum_congr rfl fun i _ => ?_; rw [pw_gwv]; ring
  rw [e,polMatC_sum,Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [polMatC_char,sub_eq_add_neg]

theorem polar_abs (s c : Bool) : ‖energyPolar s c‖ ≤ 1 := by
  have h2 : (1:ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ)=Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hp : (0:ℝ)<Real.sqrt 2 := by positivity
  unfold energyPolar
  rw [norm_div]
  have : ‖(Real.sqrt 2:ℂ)‖=Real.sqrt 2 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  rw [this,div_le_one hp]
  split_ifs <;> simp

/-- **Entry bound and support** of a trigonometric multiplier. -/
theorem polMat_trig_entry {ι : Type} [Fintype ι] (c : ι → Bool → ℂ) (h : ι → ℤ × ℤ × ℤ) (x y : J) :
    |polMat (trigSym (n:=n) (M:=M) c h) x y| ≤
      ∑ i,if jSite y=jSite x-stepOf n M (h i) then ∑ s,‖c i s‖ else 0 := by
  unfold polMat
  rw [polMatC_trig]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
  split_ifs
  · refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have a := polar_abs s (jComp x); have b := polar_abs s (jComp y)
    have := norm_nonneg (c i s)
    calc ‖c i s‖*‖energyPolar s (jComp x)‖*‖energyPolar s (jComp y)‖ ≤ ‖c i s‖*1*1 := by gcongr
      _=_ := by ring
  · simp

end
end SlabHeat3D
