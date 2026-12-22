import SlabHeat3D.FaceBandHS

/-! # M3, Lemma le:fibre: replacement on matrices that vanish in face bands

Paper (proof of Lemma le:fibre): "on a fixed time interval propagations,
stiffness powers and the matrices involved are uniform limits of
finite-range expressions, row tensor products are restrictions of tensor
products, and along each pairing every output leg is at bounded distance
from an input leg, so only inputs near the faces see the changed bonds."

`Quiet205 l d W` says that the family `W` is bounded in Hilbert–Schmidt
norm and its rows of depth at most `r` vanish along `l` for each fixed
`r`. Matched open/periodic operators agree on such families in HS norm,
for the matrix product and for the entrywise (row tensor) product, and
the property is inherited by the output.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false

section one
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Rows of depth at most `r`. -/
def cutRows (d : ι → ℕ) (r : ℕ) (W : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => if d i≤r then W i j else 0

theorem cutRows_le (d : ι → ℕ) (r : ℕ) (W : Matrix ι κ ℝ) : hsN (cutRows d r W)≤hsN W := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [cutRows,of_apply]
  split
  · exact le_rfl
  · simpa using sq_nonneg (W i j)

theorem cutRows_add (d : ι → ℕ) (r : ℕ) (W V : Matrix ι κ ℝ) :
    cutRows d r (W+V)=cutRows d r W+cutRows d r V := by
  ext i j; simp only [cutRows,of_apply,add_apply]; split <;> simp

theorem cutRows_mul (d : ι → ℕ) (r : ℕ) (W : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) :
    cutRows d r (W*B)=cutRows d r W*B := by
  ext i j; simp only [cutRows,of_apply,mul_apply]; split <;> simp

theorem cutRows_had (d : ι → ℕ) (r : ℕ) (S W : Matrix ι κ ℝ) :
    cutRows d r (S ⊙ W)=S ⊙ cutRows d r W := by
  ext i j; simp only [cutRows,of_apply,hadamard_apply]; split <;> simp

/-- The difference of a matched pair only sees rows in the band. -/
theorem match_cut {d : ι → ℕ} {e : κ → ℕ} {r : ℕ} {X Z : Matrix ι κ ℝ} (m : Match205 d e r X Z)
    (W : Matrix κ τ ℝ) : (X-Z)*W=(X-Z)*cutRows e r W := by
  ext i j
  rw [mul_apply,mul_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [cutRows,of_apply,sub_apply]
  split
  · rfl
  next h => rw [m.same i k (Or.inr (lt_of_not_ge h))]; ring

/-- Finite range moves the band by a fixed width. -/
theorem match_range {d : ι → ℕ} {e : κ → ℕ} {r : ℕ} {X Z : Matrix ι κ ℝ} (m : Match205 d e r X Z)
    (s : ℕ) (W : Matrix κ τ ℝ) :
    cutRows d s (X*W)=cutRows d s (X*cutRows e (s+r) W) := by
  ext i j
  simp only [cutRows,of_apply]
  split
  next h =>
    rw [mul_apply,mul_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [of_apply]
    split
    · rfl
    next q => rw [(m.far i k (Or.inl (by omega))).1]; ring
  · rfl

theorem match_had {d : ι → ℕ} {e : κ → ℕ} {r : ℕ} {X Z : Matrix ι κ ℝ} (m : Match205 d e r X Z)
    (W : Matrix ι κ ℝ) : (X-Z) ⊙ W=(X-Z) ⊙ cutRows d r W := by
  ext i j
  simp only [hadamard_apply,cutRows,of_apply,sub_apply]
  split
  · rfl
  next h => rw [m.same i j (Or.inl (lt_of_not_ge h))]; ring

end one

variable {Ω : Type} {l : Filter Ω} {ι κ τ : Ω → Type}
  [∀ u,Fintype (ι u)] [∀ u,DecidableEq (ι u)]
  [∀ u,Fintype (κ u)] [∀ u,DecidableEq (κ u)]
  [∀ u,Fintype (τ u)] [∀ u,DecidableEq (τ u)]
  {d : ∀ u,ι u → ℕ} {e : ∀ u,κ u → ℕ} {f : ∀ u,τ u → ℕ}

/-- Bounded in HS norm with vanishing rows in every fixed face band. -/
structure Quiet205 (l : Filter Ω) (d : ∀ u,ι u → ℕ) (W : ∀ u,Matrix (ι u) (κ u) ℝ) : Prop where
  bound : ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,hsN (W u)≤C
  band : ∀ r : ℕ,Tendsto (fun u => hsN (cutRows (d u) r (W u))) l (𝓝 0)

/-- Convergence to zero of an HS norm from an `e·C+D·o(1)` bound. -/
theorem hs_null_of_split {ρ σ : Ω → Type} [∀ u,Fintype (ρ u)] [∀ u,Fintype (σ u)]
    {V : ∀ u,Matrix (ρ u) (σ u) ℝ} {C D : ℝ} (hC : 0≤C)
    (h : ∀ δ : ℝ,0<δ → δ≤1 → ∃ g : Ω → ℝ,Tendsto g l (𝓝 0) ∧ ∀ᶠ u in l,hsN (V u)≤δ*C+D*g u) :
    Tendsto (fun u => hsN (V u)) l (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun u => ha.trans_le (hsN_nonneg _),fun a ha => ?_⟩
  obtain ⟨g,z,w⟩ := h (min 1 (a/(2*(C+1)))) (lt_min one_pos (by positivity)) (min_le_left _ _)
  have q : Tendsto (fun u => D*g u) l (𝓝 0) := by simpa using z.const_mul D
  filter_upwards [w,q.eventually_lt_const (by positivity : 0<a/2)] with u x y
  have : min 1 (a/(2*(C+1)))*C≤a/2 := by
    calc _ ≤ a/(2*(C+1))*C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC
      _ = a/2*(C/(C+1)) := by field_simp
      _ ≤ a/2*1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by linarith)]; linarith) (by positivity)
      _ = _ := mul_one _
  linarith

/-- **Replacement in a matrix product.** -/
theorem quiet_replace {A F : ∀ u,Matrix (ι u) (κ u) ℝ} {W : ∀ u,Matrix (κ u) (τ u) ℝ}
    (q : Approx205 l d e A F) (w : Quiet205 l e W) :
    Tendsto (fun u => hsN ((A u-F u)*W u)) l (𝓝 0) := by
  obtain ⟨C,c,b⟩ := q.bound
  obtain ⟨B,b0,hb⟩ := w.bound
  refine hs_null_of_split (C:=2*B) (D:=2*(C+1)) (by positivity) fun δ hδ h1 => ?_
  obtain ⟨r,a⟩ := q.approx δ hδ
  refine ⟨_,w.band r,?_⟩
  filter_upwards [b,hb,a] with u b hb a
  obtain ⟨X,Z,m,x,z⟩ := a
  have eq : (A u-F u)*W u=(A u-X-(F u-Z))*W u+(X-Z)*cutRows (e u) r (W u) := by
    rw [←match_cut m,←Matrix.add_mul]; congr 1; abel
  have n1 : ‖A u-X-(F u-Z)‖≤2*δ := (norm_sub_le _ _).trans (by linarith)
  have n2 : ‖X-Z‖≤2*(C+1) := by
    have hx : ‖X‖≤C+1 := by
      calc ‖X‖=‖A u-(A u-X)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [b.1])
    have hz : ‖Z‖≤C+1 := by
      calc ‖Z‖=‖F u-(F u-Z)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [b.2])
    exact (norm_sub_le _ _).trans (by linarith)
  rw [eq]
  calc _ ≤ _ := hsN_add _ _
    _ ≤ (2*δ)*B+2*(C+1)*hsN (cutRows (e u) r (W u)) := add_le_add
        ((hsN_mul_left _ _).trans (mul_le_mul n1 hb (hsN_nonneg _) (by positivity)))
        ((hsN_mul_left _ _).trans (mul_le_mul_of_nonneg_right n2 (hsN_nonneg _)))
    _ = _ := by ring

/-- **Replacement in a row tensor product.** -/
theorem quiet_replace_had {A F W : ∀ u,Matrix (ι u) (κ u) ℝ}
    (q : Approx205 l d e A F) (w : Quiet205 l d W) :
    Tendsto (fun u => hsN ((A u-F u) ⊙ W u)) l (𝓝 0) := by
  obtain ⟨C,c,b⟩ := q.bound
  obtain ⟨B,b0,hb⟩ := w.bound
  refine hs_null_of_split (C:=2*B) (D:=2*(C+1)) (by positivity) fun δ hδ h1 => ?_
  obtain ⟨r,a⟩ := q.approx δ hδ
  refine ⟨_,w.band r,?_⟩
  filter_upwards [b,hb,a] with u b hb a
  obtain ⟨X,Z,m,x,z⟩ := a
  have eq : (A u-F u) ⊙ W u=(A u-X-(F u-Z)) ⊙ W u+(X-Z) ⊙ cutRows (d u) r (W u) := by
    rw [←match_had m,←add_hadamard]; congr 1; abel
  have n1 : ‖A u-X-(F u-Z)‖≤2*δ := (norm_sub_le _ _).trans (by linarith)
  have n2 : ‖X-Z‖≤2*(C+1) := by
    have hx : ‖X‖≤C+1 := by
      calc ‖X‖=‖A u-(A u-X)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [b.1])
    have hz : ‖Z‖≤C+1 := by
      calc ‖Z‖=‖F u-(F u-Z)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [b.2])
    exact (norm_sub_le _ _).trans (by linarith)
  rw [eq]
  calc _ ≤ _ := hsN_add _ _
    _ ≤ (2*δ)*B+2*(C+1)*hsN (cutRows (d u) r (W u)) := add_le_add
        ((hsN_had_norm _ _).trans (mul_le_mul n1 hb (hsN_nonneg _) (by positivity)))
        ((hsN_had_norm _ _).trans (mul_le_mul_of_nonneg_right n2 (hsN_nonneg _)))
    _ = _ := by ring

/-- The output of a finite-range limit again vanishes in face bands. -/
theorem Quiet205.mul_left {A F : ∀ u,Matrix (ι u) (κ u) ℝ} {W : ∀ u,Matrix (κ u) (τ u) ℝ}
    (w : Quiet205 l e W) (q : Approx205 l d e A F) : Quiet205 l d (fun u => A u*W u) := by
  obtain ⟨C,c,b⟩ := q.bound
  obtain ⟨B,b0,hb⟩ := w.bound
  constructor
  · refine ⟨C*B,by positivity,?_⟩
    filter_upwards [b,hb] with u b hb
    exact (hsN_mul_left _ _).trans (mul_le_mul b.1 hb (hsN_nonneg _) c)
  · intro s
    refine hs_null_of_split (C:=B) (D:=C+1) b0 fun δ hδ h1 => ?_
    obtain ⟨r,a⟩ := q.approx δ hδ
    refine ⟨_,w.band (s+r),?_⟩
    filter_upwards [b,hb,a] with u b hb a
    obtain ⟨X,Z,m,x,-⟩ := a
    have hx : ‖X‖≤C+1 := by
      calc ‖X‖=‖A u-(A u-X)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith [b.1])
    have eq : cutRows (d u) s (A u*W u)=cutRows (d u) s ((A u-X)*W u)+
        cutRows (d u) s (X*cutRows (e u) (s+r) (W u)) := by
      rw [←match_range m,←cutRows_add,←Matrix.add_mul,sub_add_cancel]
    rw [eq]
    exact (hsN_add _ _).trans (add_le_add
      ((cutRows_le _ _ _).trans ((hsN_mul_left _ _).trans (mul_le_mul x hb (hsN_nonneg _) hδ.le)))
      ((cutRows_le _ _ _).trans ((hsN_mul_left _ _).trans
        (mul_le_mul_of_nonneg_right hx (hsN_nonneg _)))))

/-- Right multiplication by a bounded family. -/
theorem Quiet205.mul_right {W : ∀ u,Matrix (ι u) (κ u) ℝ} {B : ∀ u,Matrix (κ u) (τ u) ℝ}
    (w : Quiet205 l d W) (b : ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,‖B u‖≤C) :
    Quiet205 l d (fun u => W u*B u) := by
  obtain ⟨C,c,b⟩ := b
  obtain ⟨D,b0,hb⟩ := w.bound
  constructor
  · refine ⟨D*C,by positivity,?_⟩
    filter_upwards [b,hb] with u b hb
    exact (hsN_mul_right _ _).trans (mul_le_mul hb b (norm_nonneg _) b0)
  · intro s
    refine squeeze_zero' (Eventually.of_forall fun _ => hsN_nonneg _) ?_
      (by simpa using (w.band s).mul_const C)
    filter_upwards [b] with u b
    rw [cutRows_mul]
    exact (hsN_mul_right _ _).trans (mul_le_mul_of_nonneg_left b (hsN_nonneg _))

/-- Row tensor product with a bounded family. -/
theorem Quiet205.had {S W : ∀ u,Matrix (ι u) (κ u) ℝ}
    (w : Quiet205 l d W) (b : ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,‖S u‖≤C) :
    Quiet205 l d (fun u => S u ⊙ W u) := by
  obtain ⟨C,c,b⟩ := b
  obtain ⟨D,b0,hb⟩ := w.bound
  constructor
  · refine ⟨C*D,by positivity,?_⟩
    filter_upwards [b,hb] with u b hb
    exact (hsN_had_norm _ _).trans (mul_le_mul b hb (hsN_nonneg _) c)
  · intro s
    refine squeeze_zero' (Eventually.of_forall fun _ => hsN_nonneg _) ?_
      (by simpa using (w.band s).const_mul C)
    filter_upwards [b] with u b
    rw [cutRows_had]
    exact (hsN_had_norm _ _).trans (mul_le_mul_of_nonneg_right b (hsN_nonneg _))

theorem Approx205.bound_left {A F : ∀ u,Matrix (ι u) (κ u) ℝ} (q : Approx205 l d e A F) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,‖A u‖≤C := by
  obtain ⟨C,c,b⟩ := q.bound; exact ⟨C,c,b.mono fun _ h => h.1⟩

theorem Approx205.bound_right {A F : ∀ u,Matrix (ι u) (κ u) ℝ} (q : Approx205 l d e A F) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ u in l,‖F u‖≤C := by
  obtain ⟨C,c,b⟩ := q.bound; exact ⟨C,c,b.mono fun _ h => h.2⟩

theorem Approx205.symm {A F : ∀ u,Matrix (ι u) (κ u) ℝ} (q : Approx205 l d e A F) :
    Approx205 l d e F A := by
  obtain ⟨C,c,b⟩ := q.bound
  refine ⟨⟨C,c,b.mono fun _ h => h.symm⟩,fun δ hδ => ?_⟩
  obtain ⟨r,a⟩ := q.approx δ hδ
  refine ⟨r,a.mono fun u h => ?_⟩
  obtain ⟨X,Z,m,x,z⟩ := h
  exact ⟨Z,X,⟨fun i j h => (m.far i j h).symm,fun i j h => (m.same i j h).symm⟩,z,x⟩

/-- Pull an approximation back along a map of index sets. -/
theorem Approx205.pull {Ω' : Type} {l' : Filter Ω'} {g : Ω' → Ω} (t : Tendsto g l' l)
    {A F : ∀ u,Matrix (ι u) (κ u) ℝ} (q : Approx205 l d e A F) :
    Approx205 l' (fun u => d (g u)) (fun u => e (g u)) (fun u => A (g u)) (fun u => F (g u)) := by
  obtain ⟨C,c,b⟩ := q.bound
  refine ⟨⟨C,c,t.eventually b⟩,fun δ hδ => ?_⟩
  obtain ⟨r,a⟩ := q.approx δ hδ
  exact ⟨r,t.eventually a⟩

end
end SlabHeat3D.EulerSum
