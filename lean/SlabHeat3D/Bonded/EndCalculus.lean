import SlabHeat3D.Bonded.ModeSymbol

/-! # M3, Lemma st-symbol: calculus of banded and end-bounded matrices

Paper (stability.tex, before Lemma st-symbol): "Products of an end-bounded
matrix with exponentially banded matrices are end-bounded, by geometric
sums. … compositions may decrease `s`."

`Banded A C r`: `|A_{ik}|≤Ce^{-r d(i,k)}`. `EndB A C r`:
`|A_{ik}|≤Ce^{-r(d(i,k)+depth i)}`. Products of banded matrices are banded,
products with an end-bounded factor on either side are end-bounded, and
the convolution of two column matrices through the sites outside a slab is
end-bounded on the slab. Each composition halves (or quarters) the rate.
-/

namespace SlabHeat3D.Bonded
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : ℕ} [NeZero M]

/-- Exponentially banded. -/
def Banded {n : ℕ} (A : Matrix (Site n M) (Site n M) ℝ) (C r : ℝ) : Prop :=
  ∀ i k,|A i k|≤C*Real.exp (-r*slabDistance i k)

/-- End-bounded. -/
def EndB {n : ℕ} (A : Matrix (Site n M) (Site n M) ℝ) (C r : ℝ) : Prop :=
  ∀ i k,|A i k|≤C*Real.exp (-r*(slabDistance i k+depth i))

variable {n : ℕ} {A B : Matrix (Site n M) (Site n M) ℝ} {C D r : ℝ}

theorem Banded.mono (h : Banded A C r) {C' r' : ℝ} (hC : C≤C') (hr : r'≤r) : Banded A C' r' := by
  intro i k
  have d0 := slab_distance_nonneg i k
  have c0 : 0≤C := by
    have := (abs_nonneg _).trans (h i k)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  exact (h i k).trans (mul_le_mul hC (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (c0.trans hC))

theorem EndB.mono (h : EndB A C r) {C' r' : ℝ} (hC : C≤C') (hr0 : 0≤r') (hr : r'≤r) : EndB A C' r' := by
  intro i k
  have d0 := slab_distance_nonneg i k
  have p0 : (0:ℝ)≤depth i := Nat.cast_nonneg _
  have c0 : 0≤C := by
    have := (abs_nonneg _).trans (h i k)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine (h i k).trans (mul_le_mul hC (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (c0.trans hC))

theorem Banded.add (hA : Banded A C r) (hB : Banded B D r) : Banded (A+B) (C+D) r := fun i k =>
  (abs_add_le _ _).trans ((add_le_add (hA i k) (hB i k)).trans_eq (by ring))

theorem Banded.sub (hA : Banded A C r) (hB : Banded B D r) : Banded (A-B) (C+D) r := fun i k =>
  (abs_sub _ _).trans ((add_le_add (hA i k) (hB i k)).trans_eq (by ring))

theorem EndB.add (hA : EndB A C r) (hB : EndB B D r) : EndB (A+B) (C+D) r := fun i k =>
  (abs_add_le _ _).trans ((add_le_add (hA i k) (hB i k)).trans_eq (by ring))

theorem EndB.sub (hA : EndB A C r) (hB : EndB B D r) : EndB (A-B) (C+D) r := fun i k =>
  (abs_sub _ _).trans ((add_le_add (hA i k) (hB i k)).trans_eq (by ring))

theorem Banded.smul (hA : Banded A C r) (c : ℝ) : Banded (c • A) (|c| * C) r := fun i k => by
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA i k) (abs_nonneg _)

theorem EndB.smul (hA : EndB A C r) (c : ℝ) : EndB (c • A) (|c| * C) r := fun i k => by
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA i k) (abs_nonneg _)

theorem Banded.const_nonneg (hA : Banded A C r) [Nonempty (Site n M)] : 0≤C := by
  obtain ⟨i⟩ := ‹Nonempty (Site n M)›
  have := (abs_nonneg _).trans (hA i i)
  exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)

/-- A sum with a banded weight at half the rate. -/
theorem sum_geom_half {i : Site n M} {f : Site n M → ℝ} {c t : ℝ} (ht : 0<t) (hc : 0≤c)
    (h : ∀ j,|f j|≤c*Real.exp (-t*slabDistance i j)) : |∑ j,f j|≤c*geomQ t :=
  sum_le_geom i ht hc fun j _ => h j

theorem Banded.mul (hA : Banded A C r) (hB : Banded B D r) (hr : 0<r) (hC : 0≤C) (hD : 0≤D) :
    Banded (A*B) (C*D*geomQ (r/2)) (r/2) := by
  intro i k
  rw [Matrix.mul_apply]
  have := sum_geom_half (i:=i) (f:=fun j => A i j*B j k) (c:=C*D*Real.exp (-(r/2)*slabDistance i k))
    (by positivity : 0<r/2) (by positivity) fun j => by
      have tri := slab_distance_triangle i j k
      have d1 := slab_distance_nonneg i j
      have d2 := slab_distance_nonneg j k
      rw [abs_mul]
      refine (mul_le_mul (hA i j) (hB j k) (abs_nonneg _) (by positivity)).trans ?_
      have ex : Real.exp (-r*slabDistance i j)*Real.exp (-r*slabDistance j k)≤
          Real.exp (-(r/2)*slabDistance i k)*Real.exp (-(r/2)*slabDistance i j) := by
        simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      calc C*Real.exp (-r*slabDistance i j)*(D*Real.exp (-r*slabDistance j k))
          = C*D*(Real.exp (-r*slabDistance i j)*Real.exp (-r*slabDistance j k)) := by ring
        _ ≤ C*D*(Real.exp (-(r/2)*slabDistance i k)*Real.exp (-(r/2)*slabDistance i j)) := by gcongr
        _ = _ := by ring
  exact this.trans_eq (by ring)

theorem EndB.mul_banded (hA : EndB A C r) (hB : Banded B D r) (hr : 0<r) (hC : 0≤C) (hD : 0≤D) :
    EndB (A*B) (C*D*geomQ (r/2)) (r/2) := by
  intro i k
  rw [Matrix.mul_apply]
  have p0 : (0:ℝ)≤depth i := Nat.cast_nonneg _
  have := sum_geom_half (i:=i) (f:=fun j => A i j*B j k)
    (c:=C*D*Real.exp (-(r/2)*(slabDistance i k+depth i)))
    (by positivity : 0<r/2) (by positivity) fun j => by
      have tri := slab_distance_triangle i j k
      have d1 := slab_distance_nonneg i j
      have d2 := slab_distance_nonneg j k
      rw [abs_mul]
      refine (mul_le_mul (hA i j) (hB j k) (abs_nonneg _) (by positivity)).trans ?_
      have ex : Real.exp (-r*(slabDistance i j+depth i))*Real.exp (-r*slabDistance j k)≤
          Real.exp (-(r/2)*(slabDistance i k+depth i))*Real.exp (-(r/2)*slabDistance i j) := by
        simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      calc C*Real.exp (-r*(slabDistance i j+depth i))*(D*Real.exp (-r*slabDistance j k))
          = C*D*(Real.exp (-r*(slabDistance i j+depth i))*Real.exp (-r*slabDistance j k)) := by ring
        _ ≤ C*D*(Real.exp (-(r/2)*(slabDistance i k+depth i))*Real.exp (-(r/2)*slabDistance i j)) := by
            gcongr
        _ = _ := by ring
  exact this.trans_eq (by ring)

theorem Banded.mul_end (hA : Banded A C r) (hB : EndB B D r) (hr : 0<r) (hC : 0≤C) (hD : 0≤D) :
    EndB (A*B) (C*D*geomQ (r/3)) (r/3) := by
  intro i k
  rw [Matrix.mul_apply]
  have p0 : (0:ℝ)≤depth i := Nat.cast_nonneg _
  have := sum_geom_half (i:=i) (f:=fun j => A i j*B j k)
    (c:=C*D*Real.exp (-(r/3)*(slabDistance i k+depth i)))
    (by positivity : 0<r/3) (by positivity) fun j => by
      have tri := slab_distance_triangle i j k
      have d1 := slab_distance_nonneg i j
      have d2 := slab_distance_nonneg j k
      have lip := depth_lip i j
      have pj : (0:ℝ)≤depth j := Nat.cast_nonneg _
      rw [abs_mul]
      refine (mul_le_mul (hA i j) (hB j k) (abs_nonneg _) (by positivity)).trans ?_
      have ex : Real.exp (-r*slabDistance i j)*Real.exp (-r*(slabDistance j k+depth j))≤
          Real.exp (-(r/3)*(slabDistance i k+depth i))*Real.exp (-(r/3)*slabDistance i j) := by
        simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      calc C*Real.exp (-r*slabDistance i j)*(D*Real.exp (-r*(slabDistance j k+depth j)))
          = C*D*(Real.exp (-r*slabDistance i j)*Real.exp (-r*(slabDistance j k+depth j))) := by ring
        _ ≤ C*D*(Real.exp (-(r/3)*(slabDistance i k+depth i))*Real.exp (-(r/3)*slabDistance i j)) := by
            gcongr
        _ = _ := by ring
  exact this.trans_eq (by ring)

/-! ### Slab and column -/

variable {L N : ℕ}

/-- The restriction of a column matrix to a slab. -/
def restrict (hLN : L+N≤n) (A : Matrix (Site n M) (Site n M) ℝ) : Matrix (Site N M) (Site N M) ℝ :=
  Matrix.of fun i k => A (slabSite hLN i) (slabSite hLN k)

theorem Banded.restrict (hA : Banded A C r) (hLN : L+N≤n) : Banded (restrict hLN A) C r := by
  intro i k
  have := hA (slabSite hLN i) (slabSite hLN k)
  rwa [slab_distance_embed] at this

/-- The convolution through the sites outside the slab. -/
def crossing (hLN : L+N≤n) (A B : Matrix (Site n M) (Site n M) ℝ) : Matrix (Site N M) (Site N M) ℝ :=
  Matrix.of fun i k => ∑ y ∈ univ \ univ.image (slabSite hLN),A (slabSite hLN i) y*B y (slabSite hLN k)

/-- **The product of column matrices restricted to the slab** is the
product of the restrictions plus the crossing convolution. -/
theorem restrict_mul (hLN : L+N≤n) (A B : Matrix (Site n M) (Site n M) ℝ) :
    restrict hLN (A*B)=restrict hLN A*restrict hLN B+crossing hLN A B := by
  ext i k
  simp only [restrict,crossing,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [← sum_sdiff (subset_univ (univ.image (slabSite (M:=M) hLN))),
    sum_image (fun x _ y _ h => slabSite_injective hLN h)]
  ring

theorem crossing_end (hLN : L+N≤n) (hA : Banded A C r) (hB : Banded B D r) (hr : 0<r) (hC : 0≤C)
    (hD : 0≤D) : EndB (crossing hLN A B) (C*D*geomQ (r/2)) (r/4) := by
  intro i k
  simp only [crossing,Matrix.of_apply]
  have p0 : (0:ℝ)≤depth i := Nat.cast_nonneg _
  have := sum_le_geom (s:=univ \ univ.image (slabSite hLN)) (slabSite hLN i)
    (f:=fun y => A (slabSite hLN i) y*B y (slabSite hLN k))
    (c:=C*D*Real.exp (-(r/4)*(slabDistance i k+depth i))) (by positivity : 0<r/2) (by positivity)
    fun y hy => by
      have hy' : y ∉ Set.range (slabSite hLN) := by rintro ⟨x,rfl⟩; simp at hy
      have out := depth_le_outside hLN i y hy'
      have tri := slab_distance_triangle (slabSite hLN i) y (slabSite hLN k)
      rw [slab_distance_embed] at tri
      have d1 := slab_distance_nonneg (slabSite hLN i) y
      have d2 := slab_distance_nonneg y (slabSite hLN k)
      rw [abs_mul]
      refine (mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) (by positivity)).trans ?_
      have ex : Real.exp (-r*slabDistance (slabSite hLN i) y)*Real.exp (-r*slabDistance y (slabSite hLN k))≤
          Real.exp (-(r/4)*(slabDistance i k+depth i))*Real.exp (-(r/2)*slabDistance (slabSite hLN i) y) := by
        simp only [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      calc C*Real.exp (-r*slabDistance (slabSite hLN i) y)*(D*Real.exp (-r*slabDistance y (slabSite hLN k)))
          = C*D*(Real.exp (-r*slabDistance (slabSite hLN i) y)*Real.exp (-r*slabDistance y (slabSite hLN k))) := by
            ring
        _ ≤ C*D*(Real.exp (-(r/4)*(slabDistance i k+depth i))*
            Real.exp (-(r/2)*slabDistance (slabSite hLN i) y)) := by gcongr
        _ = _ := by ring
  exact this.trans_eq (by ring)

end
end SlabHeat3D.Bonded
