import SlabHeat3D.M4DirTransport
import SlabHeat3D.M4DirBand

/-!
# M4: midpoint kernels and their commutator with the open-slab stiffness

directional.tex, eq:dir-symbol ("midpoint kernels `E_n,O_n`") and the interior step of
le:dir-transport ("expand the midpoint coefficients to first order in `1/n`"). A midpoint kernel
on the slab is `E(l,l')=c((a+a')/(2n))f(a-a',x-x')` with `a,a'` the layers and `x,x'` the face
positions. Its commutator with the open-slab self-consistent stiffness
`K_H=ν²+3εv+g·(graph Laplacian)` is, for two interior layers, exactly
`3ε(v(l)-v(l'))E(l,l')+g(c(μ+h)-c(μ-h))(f(δ-1)-f(δ+1))`, `μ=(a+a')/(2n)`, `h=1/(2n)`, `δ=a-a'`:
the transverse Laplacian commutes, the potential gives the tail term, and the normal Laplacian gives
a central difference of the coefficient, i.e. `1/n` times its derivative.
-/

namespace SlabHeat3D
open Finset Matrix
noncomputable section

variable {n M : ℕ} [NeZero M]

/-- The midpoint kernel `c((a+a')/(2n))f(a-a',x-x')`. -/
def midK (n : ℕ) (c : ℝ → ℝ) (f : ℤ → Face M → ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  fun l l' => c ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))*f ((l.1:ℕ)-(l'.1:ℕ):ℤ) (l.2-l'.2)

theorem midK_transpose {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (hf : ∀ d x,f (-d) (-x)=f d x) :
    (midK n c f)ᵀ=midK n c f := by
  ext l l'
  simp only [transpose_apply,midK]
  rw [add_comm (((l'.1:ℕ):ℝ)),← hf]
  congr 2 <;> [push_cast; abel] <;> ring

theorem midK_transpose_neg {c : ℝ → ℝ} {f : ℤ → Face M → ℝ} (hf : ∀ d x,f (-d) (-x)=-f d x) :
    (midK n c f)ᵀ=-midK n c f := by
  ext l l'
  simp only [transpose_apply,midK,neg_apply]
  rw [add_comm (((l'.1:ℕ):ℝ)),← mul_neg,← hf]
  congr 2 <;> [push_cast; abel] <;> ring

theorem hartree_transpose' (ν g ε : ℝ) (v : Field n M) : (hartreeMatrix ν g ε v)ᵀ=hartreeMatrix ν g ε v := by
  rw [hartreeMatrix,transpose_add,diagonal_transpose,transpose_smul,transpose_mul,transpose_transpose]

/-- The normal part of `hartree_apply` at an interior layer. -/
theorem normal_interior' (G : ℕ → ℝ) {a : Fin (n+1)} (h0 : 0<a.val) (h1 : a.val<n) :
    (∑ j : Fin n,((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0))*(G j.succ.val-G j.castSucc.val))=
      2*G a.val-G (a.val-1)-G (a.val+1) := by
  have e1 : ∀ j : Fin n,(j.succ=a ↔ j.val=a.val-1) := fun j => by
    rw [Fin.ext_iff,Fin.val_succ]; omega
  have e2 : ∀ j : Fin n,(j.castSucc=a ↔ j.val=a.val) := fun j => by
    rw [Fin.ext_iff,Fin.coe_castSucc]
  simp_rw [e1,e2,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Fin.val_succ,Fin.coe_castSucc]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i=a.val-1 then G (i+1)-G i else 0),
    Fin.sum_univ_eq_sum_range (fun i => if i=a.val then G (i+1)-G i else 0),
    Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (by omega)),
    if_pos (Finset.mem_range.mpr h1),show a.val-1+1=a.val by omega]
  ring

theorem normal_interior (G : Fin (n+1) → ℝ) {a : Fin (n+1)} (h0 : 0<a.val) (h1 : a.val<n) :
    (∑ j : Fin n,((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0))*(G j.succ-G j.castSucc))=
      2*G a-G ⟨a.val-1,by omega⟩-G ⟨a.val+1,by omega⟩ := by
  set G' : ℕ → ℝ := fun b => if hb : b<n+1 then G ⟨b,hb⟩ else 0
  have hG : ∀ b : Fin (n+1),G b=G' b.val := fun b => by simp only [G',dif_pos b.2]
  have := normal_interior' G' h0 h1
  simp only [← hG] at this
  rw [this,hG a,hG ⟨a.val-1,by omega⟩,hG ⟨a.val+1,by omega⟩]

/-- **The commutator at two interior layers.** -/
theorem mid_comm_interior (ν g ε : ℝ) (v : Field n M) (c : ℝ → ℝ) (f : ℤ → Face M → ℝ)
    (l l' : Site n M) (h0 : 0<l.1.val) (h1 : l.1.val<n) (h0' : 0<l'.1.val) (h1' : l'.1.val<n) :
    (hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'=
      3*ε*(v l-v l')*midK n c f l l'+
        g*((c ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ)+1)/(2*n))-c ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ)-1)/(2*n)))*
          (f ((l.1:ℕ)-(l'.1:ℕ)-1:ℤ) (l.2-l'.2)-f ((l.1:ℕ)-(l'.1:ℕ)+1:ℤ) (l.2-l'.2))) := by
  set K := hartreeMatrix ν g ε v
  set E := midK n c f
  have hK := hartree_transpose' (n:=n) (M:=M) ν g ε v
  have col : (K*E) l l'=(K *ᵥ fun u => E u l') l := by simp [Matrix.mul_apply,mulVec,dotProduct]
  have row : (E*K) l l'=(K *ᵥ fun u => E l u) l' := by
    simp only [Matrix.mul_apply,mulVec,dotProduct]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_comm,← transpose_apply K u l',hK]
  obtain ⟨a,x⟩ := l; obtain ⟨a',x'⟩ := l'
  simp only at h0 h1 h0' h1'
  rw [sub_apply,col,row,hartree_apply,hartree_apply,
    normal_interior (fun b => E (b,x) (a',x')) h0 h1,normal_interior (fun b => E (a,x) (b,x')) h0' h1']
  have ca : ((a.val-1:ℕ):ℝ)=(a.val:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
  have ca' : ((a'.val-1:ℕ):ℝ)=(a'.val:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
  have za : ((a.val-1:ℕ):ℤ)=(a.val:ℤ)-1 := by omega
  have za' : ((a'.val-1:ℕ):ℤ)=(a'.val:ℤ)-1 := by omega
  simp only [E,midK,Fin.val_mk,ca,ca',za,za']
  push_cast
  have t1 : ∀ u w : ZMod M,((x.1+u,x.2+w)-x' : Face M)=(x-(x'.1-u,x'.2-w)) := fun u w => by
    ext <;> simp <;> ring
  have t2 : ∀ u w : ZMod M,((x.1-u,x.2-w)-x' : Face M)=(x-(x'.1+u,x'.2+w)) := fun u w => by
    ext <;> simp <;> ring
  have t3 : ((x.1,x.2)-x' : Face M)=x-x' := rfl
  have t4 : ((x.1-1,x.2)-x' : Face M)=x-(x'.1+1,x'.2) := by ext <;> simp <;> ring
  have t5 : ((x.1+1,x.2)-x' : Face M)=x-(x'.1-1,x'.2) := by ext <;> simp <;> ring
  have t6 : ((x.1,x.2-1)-x' : Face M)=x-(x'.1,x'.2+1) := by ext <;> simp <;> ring
  have t7 : ((x.1,x.2+1)-x' : Face M)=x-(x'.1,x'.2-1) := by ext <;> simp <;> ring
  rw [t4,t5,t6,t7]
  have q1 : ((a.val:ℝ)-1+a'.val)=(a.val+a'.val-1) := by ring
  have q2 : ((a.val:ℝ)+1+a'.val)=(a.val+a'.val+1) := by ring
  have q3 : ((a.val:ℝ)+(a'.val-1))=(a.val+a'.val-1) := by ring
  have q4 : ((a.val:ℝ)+(a'.val+1))=(a.val+a'.val+1) := by ring
  have r1 : ((a.val:ℤ)-1-a'.val)=(a.val-a'.val-1) := by ring
  have r2 : ((a.val:ℤ)+1-a'.val)=(a.val-a'.val+1) := by ring
  have r3 : ((a.val:ℤ)-(a'.val-1))=(a.val-a'.val+1) := by ring
  have r4 : ((a.val:ℤ)-(a'.val+1))=(a.val-a'.val-1) := by ring
  rw [q1,q2,q3,q4,r1,r2,r3,r4]
  ring

/-- **The central difference**: `|c(μ+h)-c(μ-h)-2hc'(μ)|≤2Bh²` for `0≤h` when `|c''|≤B` on
`[μ-h,μ+h]`. With `h=1/(2n)` the coefficient difference of [mid_comm_interior] is `c'(μ)/n` up to
`B/(2n²)`: "the second-order remainder times `n` is negligible". -/
theorem central_diff {c c1 c2 : ℝ → ℝ} {μ h B : ℝ} (hh : 0 ≤ h)
    (hc : ∀ x ∈ Set.Icc (μ-h) (μ+h),HasDerivAt c (c1 x) x) (hc1 : ∀ x ∈ Set.Icc (μ-h) (μ+h),HasDerivAt c1 (c2 x) x)
    (hB : ∀ x ∈ Set.Icc (μ-h) (μ+h),|c2 x| ≤ B) :
    |c (μ+h)-c (μ-h)-2*h*c1 μ| ≤ 2*B*h^2 := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB μ ⟨by linarith,by linarith⟩)
  -- `|c'(μ±s)-c'(μ)|≤Bs`
  have lip : ∀ y ∈ Set.Icc (μ-h) (μ+h),|c1 y-c1 μ| ≤ B*|y-μ| := by
    intro y hy
    have := (convex_Icc (μ-h) (μ+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hc1 x hx).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hB x hx)
      (show μ ∈ Set.Icc (μ-h) (μ+h) from ⟨by linarith,by linarith⟩) hy
    simpa [Real.norm_eq_abs] using this
  set φ : ℝ → ℝ := fun s => c (μ+s)-c (μ-s)-2*s*c1 μ
  have hφ : ∀ s ∈ Set.Icc 0 h,HasDerivAt φ (c1 (μ+s)+c1 (μ-s)-2*c1 μ) s := by
    intro s hs
    have a1 := (hc (μ+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩).comp s ((hasDerivAt_id s).const_add μ)
    have a2 := (hc (μ-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩).comp s ((hasDerivAt_id s).const_sub μ)
    have a3 := ((hasDerivAt_id s).const_mul (2:ℝ)).mul_const (c1 μ)
    convert (a1.sub a2).sub a3 using 1; simp
  have hφb : ∀ s ∈ Set.Icc 0 h,‖c1 (μ+s)+c1 (μ-s)-2*c1 μ‖ ≤ 2*B*h := by
    intro s hs
    have e1 := lip (μ+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have e2 := lip (μ-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
    rw [show μ+s-μ=s by ring,abs_of_nonneg hs.1] at e1
    rw [show μ-s-μ=-s by ring,abs_neg,abs_of_nonneg hs.1] at e2
    rw [Real.norm_eq_abs,show c1 (μ+s)+c1 (μ-s)-2*c1 μ=(c1 (μ+s)-c1 μ)+(c1 (μ-s)-c1 μ) by ring]
    have := mul_le_mul_of_nonneg_left hs.2 B0
    linarith [abs_add_le (c1 (μ+s)-c1 μ) (c1 (μ-s)-c1 μ)]
  have := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hφ x hx).hasDerivWithinAt) hφb ⟨le_rfl,hh⟩ ⟨hh,le_rfl⟩
  simp only [φ,Real.norm_eq_abs,add_zero,sub_zero,mul_zero,zero_mul,sub_self] at this
  rw [abs_of_nonneg hh] at this
  calc _ ≤ 2*B*h*h := this
    _=2*B*h^2 := by ring

/-- `K_H` has normal range one. -/
theorem hartree_range (ν g ε : ℝ) (v : Field n M) (l u : Site n M) (h : l.1.val+2 ≤ u.1.val ∨ u.1.val+2 ≤ l.1.val) :
    hartreeMatrix ν g ε v l u=0 := by
  have e : hartreeMatrix ν g ε v l u=(hartreeMatrix ν g ε v *ᵥ Pi.single u 1) l := by
    simp [mulVec,dotProduct,Pi.single_apply]
  rw [e]
  obtain ⟨a,x⟩ := l
  rw [hartree_apply]
  have z : ∀ b : Fin (n+1),∀ y : Face M,(b.val+1 ≥ a.val ∧ b.val ≤ a.val+1) → (Pi.single u (1:ℝ) : Field n M) (b,y)=0 := by
    intro b y hb
    rw [Pi.single_apply,if_neg]
    intro hbu; rw [← hbu] at h; simp only at h; omega
  have z0 : ∀ y,(Pi.single u (1:ℝ) : Field n M) (a,y)=0 := fun y => z a y ⟨by omega,by omega⟩
  rw [z0,z0,z0,z0,z0]
  have hs : ∀ j : Fin n,((if j.succ=a then (1:ℝ) else 0)-(if j.castSucc=a then 1 else 0))*
      ((Pi.single u (1:ℝ) : Field n M) (j.succ,x)-(Pi.single u (1:ℝ) : Field n M) (j.castSucc,x))=0 := by
    intro j
    by_cases h1 : j.succ=a
    · rw [z j.succ x ⟨by omega,by rw [h1]; omega⟩,z j.castSucc x ⟨by
        have := congrArg Fin.val h1; simp at this; simp; omega,by
        have := congrArg Fin.val h1; simp at this; simp; omega⟩]; ring
    · by_cases h2 : j.castSucc=a
      · rw [z j.succ x ⟨by have := congrArg Fin.val h2; simp at this; simp; omega,by
          have := congrArg Fin.val h2; simp at this; simp; omega⟩,z j.castSucc x ⟨by rw [h2]; omega,by
          rw [h2]; omega⟩]; ring
      · simp [h1,h2]
  simp [hs]

/-- **First order of the interior commutator.** At two interior layers, `n[K_H,E]` minus the
potential tail is `g c'(μ)(f(δ-1)-f(δ+1))`, `μ=(a+a')/(2n)`, up to `gB/(2n)·|f(δ-1)-f(δ+1)|`
when `|c''|≤B` on `[0,1]`. -/
theorem mid_comm_first (ν g ε : ℝ) (hg : 0 ≤ g) (v : Field n M) {c c1 c2 : ℝ → ℝ} {B : ℝ}
    (hc : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt c (c1 x) x) (hc1 : ∀ x ∈ Set.Icc (0:ℝ) 1,HasDerivAt c1 (c2 x) x)
    (hB : ∀ x ∈ Set.Icc (0:ℝ) 1,|c2 x| ≤ B) (f : ℤ → Face M → ℝ)
    (l l' : Site n M) (h0 : 0<l.1.val) (h1 : l.1.val<n) (h0' : 0<l'.1.val) (h1' : l'.1.val<n) :
    |(n:ℝ)*((hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'-
        3*ε*(v l-v l')*midK n c f l l')-
      g*c1 ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))*
        (f ((l.1:ℕ)-(l'.1:ℕ)-1:ℤ) (l.2-l'.2)-f ((l.1:ℕ)-(l'.1:ℕ)+1:ℤ) (l.2-l'.2))| ≤
      g*B/(2*n)*|f ((l.1:ℕ)-(l'.1:ℕ)-1:ℤ) (l.2-l'.2)-f ((l.1:ℕ)-(l'.1:ℕ)+1:ℤ) (l.2-l'.2)| := by
  rw [mid_comm_interior ν g ε v c f l l' h0 h1 h0' h1']
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  set a : ℝ := ((l.1:ℕ):ℝ); set a' : ℝ := ((l'.1:ℕ):ℝ)
  set F := f ((l.1:ℕ)-(l'.1:ℕ)-1:ℤ) (l.2-l'.2)-f ((l.1:ℕ)-(l'.1:ℕ)+1:ℤ) (l.2-l'.2)
  set μ : ℝ := (a+a')/(2*n); set h : ℝ := 1/(2*n)
  have ha : 1 ≤ a ∧ a+1 ≤ n := ⟨by simp only [a]; exact_mod_cast Nat.succ_le_of_lt h0,by simp only [a]; exact_mod_cast Nat.succ_le_of_lt h1⟩
  have ha' : 1 ≤ a' ∧ a'+1 ≤ n := ⟨by simp only [a']; exact_mod_cast Nat.succ_le_of_lt h0',by simp only [a']; exact_mod_cast Nat.succ_le_of_lt h1'⟩
  have sub : Set.Icc (μ-h) (μ+h) ⊆ Set.Icc 0 1 := by
    intro x hx
    have e1 : μ-h=(a+a'-1)/(2*n) := by simp only [μ,h]; ring
    have e2 : μ+h=(a+a'+1)/(2*n) := by simp only [μ,h]; ring
    rw [e1,e2] at hx
    constructor
    · exact le_trans (div_nonneg (by linarith) (by positivity)) hx.1
    · refine hx.2.trans ?_
      rw [div_le_one (by positivity)]; linarith
  have cd := central_diff (show 0 ≤ h by positivity) (fun x hx => hc x (sub hx)) (fun x hx => hc1 x (sub hx))
    (fun x hx => hB x (sub hx))
  have e1 : (a+a'+1)/(2*n)=μ+h := by simp only [μ,h]; ring
  have e2 : (a+a'-1)/(2*n)=μ-h := by simp only [μ,h]; ring
  rw [e1,e2]
  have e3 : (n:ℝ)*(3*ε*(v l-v l')*midK n c f l l'+g*((c (μ+h)-c (μ-h))*F)-3*ε*(v l-v l')*midK n c f l l')-
      g*c1 μ*F=g*n*F*(c (μ+h)-c (μ-h)-2*h*c1 μ) := by
    simp only [h]; field_simp; ring
  rw [e3,abs_mul,abs_mul,abs_mul,abs_of_nonneg hg,abs_of_pos hn]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl,zero_le_one⟩)
  calc g*n*(|F|)*(|c (μ+h)-c (μ-h)-2*h*c1 μ|) ≤ g*n*(|F|)*(2*B*h^2) :=
        mul_le_mul_of_nonneg_left cd (by positivity)
    _=g*B/(2*n)*(|F|) := by simp only [h]; field_simp

/-- A profile of normal range `R`. -/
def NRange (R : ℕ) (f : ℤ → Face M → ℝ) : Prop := ∀ d y,(R:ℤ)<(|d|) → f d y=0

theorem midK_range {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f) (c : ℝ → ℝ) (l l' : Site n M)
    (h : R+1 ≤ l.1.val-l'.1.val ∨ R+1 ≤ l'.1.val-l.1.val) : midK n c f l l'=0 := by
  simp only [midK]
  have hd : (R:ℤ)<(|((l.1:ℕ):ℤ)-((l'.1:ℕ):ℤ)|) := by
    rcases h with h|h
    · exact lt_abs.mpr (Or.inl (by omega))
    · exact lt_abs.mpr (Or.inr (by omega))
  rw [hf _ _ hd,mul_zero]

/-- **Normal range of the commutator**: `[K_H,E]` vanishes between layers at distance at least
`R+2`, so all its entries outside the interior pairs lie within `R+1` layers of a face. -/
theorem mid_comm_range (ν g ε : ℝ) (v : Field n M) {R : ℕ} {f : ℤ → Face M → ℝ} (hf : NRange R f)
    (c : ℝ → ℝ) (l l' : Site n M) (h : R+2 ≤ l.1.val-l'.1.val ∨ R+2 ≤ l'.1.val-l.1.val) :
    (hartreeMatrix ν g ε v*midK n c f-midK n c f*hartreeMatrix ν g ε v) l l'=0 := by
  rw [sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  have z1 : ∀ u : Site n M,hartreeMatrix ν g ε v l u*midK n c f u l'=0 := by
    intro u
    by_cases hu : l.1.val+2 ≤ u.1.val ∨ u.1.val+2 ≤ l.1.val
    · rw [hartree_range ν g ε v l u hu,zero_mul]
    · rw [midK_range hf c u l' (by omega),mul_zero]
  have z2 : ∀ u : Site n M,midK n c f l u*hartreeMatrix ν g ε v u l'=0 := by
    intro u
    by_cases hu : u.1.val+2 ≤ l'.1.val ∨ l'.1.val+2 ≤ u.1.val
    · rw [hartree_range ν g ε v u l' hu,mul_zero]
    · rw [midK_range hf c l u (by omega),zero_mul]
  simp [z1,z2]

/-- **Freezing the midpoint coefficient in a commutator.** For an `L`-Lipschitz coefficient `c`
and any matrix `W`, the commutator `[W,E_c]` differs entrywise from `c(μ_{ll'})[W,E_1]` by at most
`L/(2n)·∑_u(|W_{lu}||u-l||f(u-l')|+|f(l-u)||u-l'||W_{ul'}|)`. -/
theorem mid_freeze (W : Matrix (Site n M) (Site n M) ℝ) {c : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x y,|c x-c y| ≤ L*|x-y|) (f : ℤ → Face M → ℝ) (l l' : Site n M) :
    |(W*midK n c f-midK n c f*W) l l'-
        c ((((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))*(W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l'| ≤
      L/(2*n)*∑ u,((abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))+
        (abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (W u l'))) := by
  set μ0 := (((l.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n)
  have e : (W*midK n c f-midK n c f*W) l l'-c μ0*(W*midK n (fun _ => 1) f-midK n (fun _ => 1) f*W) l l'=
      ∑ u,(W l u*((c ((((u.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n))-c μ0)*f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2))-
        (c ((((l.1:ℕ):ℝ)+((u.1:ℕ):ℝ))/(2*n))-c μ0)*f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)*W u l') := by
    simp only [sub_apply,Matrix.mul_apply,midK,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [e,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  have h1 := hc ((((u.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n)) μ0
  have h2 := hc ((((l.1:ℕ):ℝ)+((u.1:ℕ):ℝ))/(2*n)) μ0
  have d1 : |(((u.1:ℕ):ℝ)+((l'.1:ℕ):ℝ))/(2*n)-μ0|=(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))/(2*n) := by
    simp only [μ0]; rw [← sub_div,abs_div]; congr 1; · ring_nf
    · rw [abs_of_nonneg (by positivity)]
  have d2 : |(((l.1:ℕ):ℝ)+((u.1:ℕ):ℝ))/(2*n)-μ0|=(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))/(2*n) := by
    simp only [μ0]; rw [← sub_div,abs_div]; congr 1; · ring_nf
    · rw [abs_of_nonneg (by positivity)]
  rw [d1] at h1; rw [d2] at h2
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg (W l u)))
    (abs_nonneg (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))
  have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (abs_nonneg (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2))))
    (abs_nonneg (W u l'))
  have e1 : (abs (W l u))*(L*((abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))/(2*n)))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))=
      L/(2*n)*((abs (W l u))*(abs (((u.1:ℕ):ℝ)-((l.1:ℕ):ℝ)))*(abs (f ((u.1:ℕ)-(l'.1:ℕ):ℤ) (u.2-l'.2)))) := by ring
  have e2 : L*((abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))/(2*n))*(abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (W u l'))=
      L/(2*n)*((abs (f ((l.1:ℕ)-(u.1:ℕ):ℤ) (l.2-u.2)))*(abs (((u.1:ℕ):ℝ)-((l'.1:ℕ):ℝ)))*(abs (W u l'))) := by ring
  rw [e1] at a1; rw [e2] at a2
  rw [mul_add]
  linarith

end
end SlabHeat3D
