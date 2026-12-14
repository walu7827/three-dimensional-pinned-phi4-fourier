import SlabHeat3D.SpecRecursion
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Logic.Equiv.Fin.Basic

/-! # M3, Lemma st-symbol: the slab as a reflected periodization

Paper (proof of Lemma st-symbol): "On the column, `N_3H` is an even
convolution in the normal direction with multiplier `f(-2cosθ)` … Its
restriction to the slab differs from `f(P)` by an end-bounded matrix …
because `P` is the even extension by half a lattice step at each end
followed by periodization with period `2N`; the two reflected images and
the far periodic images are controlled by the exponential tail of the
convolution."

For an even summable kernel `c` on `ℤ` put
`R_{ij}=Σ_m (c(i-j+2Nm)+c(i+j+1+2Nm))`. Then `R` acts on the cosine
eigenvectors `u_k(i)=cos((i+½)θ_k)`, `θ_k=kπ/N`, of `P` by the symbol
`F(θ_k)=Σ_mc_m cos(mθ_k)`. Hence `R=f(P)` whenever `f(-2cosθ)=F(θ)`.
-/

namespace SlabHeat3D
open Real Finset Matrix

noncomputable section

variable {N : ℕ}

/-- The even extension by half a lattice step followed by periodization. -/
def reflMat (c : ℤ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
  ∑' m : ℤ,(c ((i:ℤ)-j+2*N*m)+c ((i:ℤ)+j+1+2*N*m))

/-- The symbol `F(θ)=Σ_m c_m cos(mθ)`. -/
def symbolOf (c : ℤ → ℝ) (θ : ℝ) : ℝ := ∑' m : ℤ,c m*cos (m*θ)

theorem summable_shift {c : ℤ → ℝ} (hc : Summable c) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    Summable (fun m : ℤ => c (a+b*m)) :=
  hc.comp_injective (fun x y h => by simpa [hb] using h)

theorem summable_mul_cos {c : ℤ → ℝ} (hc : Summable (fun m => |c m|)) (f : ℤ → ℝ) :
    Summable (fun m => c m*cos (f m)) :=
  Summable.of_norm_bounded hc fun m => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem summable_mul_sin {c : ℤ → ℝ} (hc : Summable (fun m => |c m|)) (f : ℤ → ℝ) :
    Summable (fun m => c m*sin (f m)) :=
  Summable.of_norm_bounded hc fun m => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

/-- The convolution of an even kernel with a shifted cosine. -/
theorem conv_cos {c : ℤ → ℝ} (hc : Summable (fun m => |c m|)) (heven : ∀ m,c (-m)=c m)
    (θ : ℝ) (i : ℤ) :
    (∑' l : ℤ,c (i-l)*cos ((l+1/2)*θ))=symbolOf c θ*cos ((i+1/2)*θ) := by
  have e1 : (∑' l : ℤ,c (i-l)*cos ((l+1/2)*θ))=∑' m : ℤ,c m*cos (((i:ℝ)+1/2)*θ-m*θ) := by
    rw [← (Equiv.subLeft i).tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [Equiv.subLeft_apply,sub_sub_cancel]
    congr 2; push_cast; ring
  have sinz : (∑' m : ℤ,c m*sin (m*θ))=0 := by
    have h := (Equiv.neg ℤ).tsum_eq (fun m => c m*sin (m*θ))
    simp only [Equiv.neg_apply,heven,Int.cast_neg,neg_mul,sin_neg,mul_neg,tsum_neg] at h
    linarith
  rw [e1]
  have : (fun m : ℤ => c m*cos (((i:ℝ)+1/2)*θ-m*θ))=
      fun m => cos (((i:ℝ)+1/2)*θ)*(c m*cos (m*θ))+sin (((i:ℝ)+1/2)*θ)*(c m*sin (m*θ)) := by
    funext m; rw [cos_sub]; ring
  rw [this,((summable_mul_cos hc _).mul_left _).tsum_add ((summable_mul_sin hc _).mul_left _),
    tsum_mul_left,tsum_mul_left,sinz,mul_zero,add_zero,symbolOf,mul_comm]

/-- **`R` is diagonal on the cosine basis with the symbol as eigenvalue.** -/
theorem reflMat_eigen [NeZero N] {c : ℤ → ℝ} (hc : Summable (fun m => |c m|)) (heven : ∀ m,c (-m)=c m)
    {θ : ℝ} {k : ℤ} (hθ : N*θ=k*π) (i : Fin N) :
    (∑ j,reflMat c N i j*cos ((((j:ℕ):ℝ)+1/2)*θ))=symbolOf c θ*cos ((((i:ℕ):ℝ)+1/2)*θ) := by
  have hcs : Summable c := hc.of_abs
  set u : ℤ → ℝ := fun l => cos ((l+1/2)*θ)
  have per (l q : ℤ) : u (l+2*N*q)=u l := by
    simp only [u]; push_cast
    rw [show ((l:ℝ)+2*N*q+1/2)*θ=((l:ℝ)+1/2)*θ+(2*k*q : ℤ)*π by push_cast; linear_combination (2*q:ℝ)*hθ]
    rw [show ((2*k*q : ℤ):ℝ)*π=((k*q : ℤ):ℝ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]
  have refl (l : ℤ) : u (-1-l)=u l := by
    simp only [u]; push_cast
    rw [show ((-1:ℝ)-l+1/2)*θ=-((l+1/2)*θ) by ring,cos_neg]
  have conv := conv_cos hc heven θ i
  -- the summand on ℤ
  set f : ℤ → ℝ := fun l => c (i-l)*u l
  have fs : Summable f :=
    Summable.of_norm_bounded (hc.comp_injective (sub_right_injective : Function.Injective (fun l : ℤ => ((i:ℕ):ℤ)-l)))
      fun l => by
        simp only [f,u,Real.norm_eq_abs,abs_mul,Function.comp]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  -- decompose `ℤ ≃ ℤ × Fin (N+N)`
  haveI : NeZero (N+N) := ⟨by have := NeZero.ne N; omega⟩
  set e := (Equiv.prodComm (Fin (N+N)) ℤ).trans (Int.divModEquiv (N+N)).symm
  have he (p : Fin (N+N) × ℤ) : e p=p.2*((N+N:ℕ):ℤ)+(p.1:ℕ) := rfl
  have hs : HasSum (f ∘ e) (∑' l,f l) := (e.hasSum_iff).mpr fs.hasSum
  have fib (r : Fin (N+N)) : HasSum (fun q => (f ∘ e) (r,q)) (∑' q,(f ∘ e) (r,q)) := by
    refine (Summable.hasSum ?_)
    exact fs.comp_injective (e.injective.comp (Prod.mk_right_injective r))
  have tot : (∑' l,f l)=∑ r : Fin (N+N),∑' q,(f ∘ e) (r,q) :=
    (hs.prod_fiberwise fib).unique (hasSum_fintype _)
  rw [Fin.sum_univ_add] at tot
  -- the two halves
  have lo (j : Fin N) : (∑' q,(f ∘ e) (Fin.castAdd N j,q))=
      (∑' m : ℤ,c ((i:ℤ)-j+2*N*m))*cos ((((j:ℕ):ℝ)+1/2)*θ) := by
    rw [← tsum_mul_right,← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [Function.comp,he,f,Fin.coe_castAdd,Equiv.neg_apply]
    have a0 : -q*((N+N:ℕ):ℤ)+((j:ℕ):ℤ)=((j:ℕ):ℤ)+2*N*(-q) := by push_cast; ring
    have a1 : ((i:ℕ):ℤ)-(((j:ℕ):ℤ)+2*N*(-q))=((i:ℕ):ℤ)-((j:ℕ):ℤ)+2*N*q := by ring
    rw [a0,per,a1]; simp only [u]; push_cast; rfl
  have hi (j : Fin N) : (∑' q,(f ∘ e) (Fin.natAdd N (Fin.rev j),q))=
      (∑' m : ℤ,c ((i:ℤ)+j+1+2*N*m))*cos ((((j:ℕ):ℝ)+1/2)*θ) := by
    rw [← tsum_mul_right,← (Equiv.subLeft (-1:ℤ)).tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [Function.comp,he,f,Fin.coe_natAdd,Fin.val_rev,Equiv.subLeft_apply]
    have jl := j.isLt
    have a0 : (-1-q)*((N+N:ℕ):ℤ)+((N+(N-(j+1)):ℕ):ℤ)=(-1-((j:ℕ):ℤ))+2*N*(-q) := by
      push_cast [Nat.cast_sub (show (j:ℕ)+1 ≤ N by omega)]; ring
    have a1 : ((i:ℕ):ℤ)-((-1-((j:ℕ):ℤ))+2*N*(-q))=((i:ℕ):ℤ)+((j:ℕ):ℤ)+1+2*N*q := by ring
    rw [a0,per,refl,a1]; simp only [u]; push_cast; rfl
  have hi' : (∑ r : Fin N,∑' q,(f ∘ e) (Fin.natAdd N r,q))=
      ∑ j : Fin N,(∑' m : ℤ,c ((i:ℤ)+j+1+2*N*m))*cos ((((j:ℕ):ℝ)+1/2)*θ) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    exact sum_congr rfl fun j _ => by rw [Fin.revPerm_apply,hi]
  simp only [lo] at tot
  rw [hi'] at tot
  have conv' : (∑' l,f l)=symbolOf c θ*cos ((((i:ℕ):ℝ)+1/2)*θ) := by
    rw [show (∑' l,f l)=∑' l : ℤ,c (((i:ℕ):ℤ)-l)*cos ((l+1/2)*θ) from rfl,conv]; push_cast; rfl
  rw [← conv',tot,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [reflMat,(summable_shift hcs _ (by have := NeZero.ne N; positivity)).tsum_add
    (summable_shift hcs _ (by have := NeZero.ne N; positivity))]
  ring

/-- The cosine vectors are the eigenvectors of `P`: `Pu_k=-2cosθ_k u_k`. -/
theorem path_cos_eigen {θ : ℝ} {k : ℤ} (hθ : N*θ=k*π) :
    pathMatrix N *ᵥ (fun j : Fin N => cos ((((j:ℕ):ℝ)+1/2)*θ))=
      (-2*cos θ) • (fun j : Fin N => cos ((((j:ℕ):ℝ)+1/2)*θ)) := by
  set u : ℤ → ℝ := fun l => cos ((l+1/2)*θ)
  have hl : u (-1)=u 0 := by
    simp only [u]; push_cast; rw [show ((-1:ℝ)+1/2)*θ=-((0+1/2)*θ) by ring,cos_neg]
  have hr : u N=u ((N:ℤ)-1) := by
    simp only [u]; push_cast
    rw [show ((N:ℝ)+1/2)*θ=k*π+θ/2 by linear_combination hθ,
      show ((N:ℝ)-1+1/2)*θ=k*π-θ/2 by linear_combination hθ,cos_add,cos_sub]
    rw [sin_int_mul_pi]; ring
  have e : (fun j : Fin N => cos ((((j:ℕ):ℝ)+1/2)*θ))=slabVec N u := by
    funext j; simp [slabVec,u]
  rw [e]; funext i
  rw [pathMatrix_mulVec u hl hr i]
  simp only [Pi.smul_apply,smul_eq_mul,slabVec,u]; push_cast
  rw [show (((i:ℕ):ℝ)-1+1/2)*θ=(((i:ℕ):ℝ)+1/2)*θ-θ by ring,
    show (((i:ℕ):ℝ)+1+1/2)*θ=(((i:ℕ):ℝ)+1/2)*θ+θ by ring,cos_add,cos_sub]
  ring

/-! ### End bound of the reflected and periodic images -/

theorem summable_exp_abs {s : ℝ} (hs : 0<s) : Summable (fun m : ℤ => Real.exp (-s*|(m:ℝ)|)) := by
  have g : Summable (fun k : ℕ => Real.exp (-s*(k:ℝ))) := by
    have : (fun k : ℕ => Real.exp (-s*(k:ℝ)))=fun k => Real.exp (-s)^k := by
      funext k; rw [← Real.exp_nat_mul]; ring_nf
    rw [this]; exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using g
  · simpa using g

/-- `Σ_m e^{-s|m|}`. -/
def geomZ (s : ℝ) : ℝ := ∑' m : ℤ,Real.exp (-s*|(m:ℝ)|)

/-- **The slab restriction of the column convolution differs from
`R=f(P)` by an end-bounded matrix.** -/
theorem reflMat_end [NeZero N] {c : ℤ → ℝ} {s C : ℝ} (hs : 0<s) (hC : 0 ≤ C)
    (hdec : ∀ m,|c m| ≤ C*Real.exp (-s*|(m:ℝ)|)) (i j : Fin N) :
    |reflMat c N i j-c ((i:ℤ)-j)| ≤ 2*C*Real.exp s*geomZ s*
      (Real.exp (-s*((i:ℕ)+(j:ℕ)))+Real.exp (-s*(2*((N:ℝ)-1)-(i:ℕ)-(j:ℕ)))) := by
  have N1 : (1:ℝ) ≤ N := by have := NeZero.ne N; exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set E := Real.exp (-s*((i:ℕ)+(j:ℕ)))+Real.exp (-s*(2*((N:ℝ)-1)-(i:ℕ)-(j:ℕ)))
  have hi : ((i:ℕ):ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  have hj : ((j:ℕ):ℝ)+1 ≤ N := by exact_mod_cast j.isLt
  have i0 : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have j0 : (0:ℝ) ≤ (j:ℕ) := Nat.cast_nonneg _
  set b : ℤ → ℝ := fun m => C*Real.exp s*E*Real.exp (-s*|(m:ℝ)|)
  have bs : Summable b := (summable_exp_abs hs).mul_left _
  -- a distance `≥ a+|m|-1` with `a` one of the two end distances gives the bound `b m`
  have term (y : ℤ) (m : ℤ) (h : (((i:ℕ):ℝ)+(j:ℕ)+|(m:ℝ)|-1 ≤ |(y:ℝ)|) ∨
      (2*((N:ℝ)-1)-(i:ℕ)-(j:ℕ)+|(m:ℝ)|-1 ≤ |(y:ℝ)|)) : |c y| ≤ b m := by
    refine (hdec y).trans ?_
    simp only [b,E]
    have e1 (d : ℝ) (hd : d+|(m:ℝ)|-1 ≤ |(y:ℝ)|) :
        C*Real.exp (-s*|(y:ℝ)|) ≤ C*Real.exp s*Real.exp (-s*d)*Real.exp (-s*|(m:ℝ)|) := by
      rw [mul_assoc C,mul_assoc C,← Real.exp_add,← Real.exp_add]
      gcongr; nlinarith
    rcases h with h|h
    · refine (e1 _ h).trans ?_
      have : 0 ≤ C*Real.exp s*Real.exp (-s*(2*((N:ℝ)-1)-(i:ℕ)-(j:ℕ)))*Real.exp (-s*|(m:ℝ)|) := by positivity
      nlinarith
    · refine (e1 _ h).trans ?_
      have : 0 ≤ C*Real.exp s*Real.exp (-s*((i:ℕ)+(j:ℕ)))*Real.exp (-s*|(m:ℝ)|) := by positivity
      nlinarith
  -- direct images, `m ≠ 0`
  have dir (m : ℤ) (hm : m ≠ 0) : |c ((i:ℤ)-j+2*N*m)| ≤ b m := by
    refine term _ m (Or.inr ?_)
    push_cast
    rcases lt_or_gt_of_ne hm with h|h
    · have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_neg (by linarith : (m:ℝ)<0)]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
    · have : (1:ℝ) ≤ m := by exact_mod_cast h
      rw [abs_of_pos (by linarith : (0:ℝ)<m)]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
  -- reflected images
  have ref (m : ℤ) : |c ((i:ℤ)+j+1+2*N*m)| ≤ b m := by
    push_cast
    rcases lt_or_ge m 0 with h|h
    · refine term _ m (Or.inr ?_)
      have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      push_cast
      rw [abs_of_neg (by linarith : (m:ℝ)<0)]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
    · refine term _ m (Or.inl ?_)
      have : (0:ℝ) ≤ m := by exact_mod_cast h
      push_cast
      rw [abs_of_nonneg this]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
  have hcs : Summable c := by
    refine Summable.of_norm_bounded ((summable_exp_abs hs).mul_left C) fun m => ?_
    rw [Real.norm_eq_abs]; exact hdec m
  have s1 : Summable (fun m : ℤ => c ((i:ℤ)-j+2*N*m)) :=
    summable_shift hcs _ (by have := NeZero.ne N; positivity)
  have s2 : Summable (fun m : ℤ => c ((i:ℤ)+j+1+2*N*m)) :=
    summable_shift hcs _ (by have := NeZero.ne N; positivity)
  set g1 : ℤ → ℝ := fun m => if m=0 then 0 else c ((i:ℤ)-j+2*N*m)
  have g1s : Summable g1 := by
    refine Summable.of_norm_bounded bs fun m => ?_
    simp only [g1,Real.norm_eq_abs]
    split_ifs with h
    · simp only [abs_zero,b]; positivity
    · exact dir m h
  have split : reflMat c N i j-c ((i:ℤ)-j)=(∑' m,g1 m)+∑' m : ℤ,c ((i:ℤ)+j+1+2*N*m) := by
    rw [reflMat,s1.tsum_add s2,s1.tsum_eq_add_tsum_ite 0]
    simp only [mul_zero,add_zero,g1]; ring
  have bd {g : ℤ → ℝ} (gs : Summable g) (h : ∀ m,|g m| ≤ b m) : |∑' m,g m| ≤ ∑' m,b m := by
    rw [abs_le]; constructor
    · have := bs.neg.tsum_le_tsum (fun m => by have := h m; rw [abs_le] at this; linarith) gs
      rw [tsum_neg] at this; linarith
    · exact gs.tsum_le_tsum (fun m => (le_abs_self _).trans (h m)) bs
  have tb : (∑' m,b m)=C*Real.exp s*E*geomZ s := by simp only [b]; rw [tsum_mul_left]; rfl
  rw [split]
  refine (abs_add_le _ _).trans ?_
  have h1 := bd g1s (fun m => by
    simp only [g1]; split_ifs with h
    · simp only [abs_zero,b]; positivity
    · exact dir m h)
  have h2 := bd s2 ref
  rw [tb] at h1 h2
  linarith

end
end SlabHeat3D
