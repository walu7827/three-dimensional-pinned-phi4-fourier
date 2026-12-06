import SlabHeat3D.Marks215Step
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "Mat" => Matrix I I ℝ
variable {k d : ℕ}
local notation "Sh" => Fin 2 → Equiv.Perm I
local notation "X" => ComplexSlots J k
local notation "V" => slabVolume n M
local notation "C₂" => Fin 2 → Bool
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

theorem reads215.mono {B : Mat} {h D E : ℝ} {x : X} (q : reads215 B h x D) (le : D≤E) :
    reads215 B h x E := fun e σ c => (q e σ c).trans le

theorem reads215.smul {B : Mat} {h D : ℝ} {x : X} (q : reads215 B h x D) (z : ℂ) :
    reads215 B h (z • x) (‖z‖*D) := by
  intro j e σ c
  rw [size193_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (q e σ c) (norm_nonneg _)

theorem reads215.sym {B : Mat} {h D : ℝ} {x : X} (hn : 0<n) (q : reads215 B h x D) :
    reads215 B h (symSlots x) D := by
  have sn : 0<Real.sqrt n := by positivity
  intro j e σ c
  rw [←le_div_iff₀' sn]
  exact sym_read215 B h σ c e x (fun f => (le_div_iff₀' sn).mpr (q f σ c))

theorem reads_sum215 {Y₀ : Type} [Fintype Y₀] {B : Mat} {h D : ℝ} (hn : 0<n)
    (x : Y₀ → X) (q : ∀ i,reads215 B h (x i) D) :
    reads215 B h (∑ i,x i) ((Fintype.card Y₀:ℝ)*D) := by
  have sn : 0<Real.sqrt n := by positivity
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  intro j e σ c
  rw [←le_div_iff₀' sn,size193,div_le_iff₀ vp,mul_div_assoc,mul_assoc]
  change cLength (readMap215 B h σ c e (∑ i,x i))≤_
  rw [map_sum]
  have g := coeff_sum univ (fun i => readMap215 B h σ c e (x i)) (D/Real.sqrt n*Real.sqrt V)
    (fun i _ => (div_le_iff₀ vp).mp ((le_div_iff₀' sn).mpr (q i e σ c)))
  rw [card_univ] at g
  simpa only [←Finset.sum_apply] using g

theorem outer215.scaled {B : Mat} {D : G} {h u Z H : ℝ} (hn : 0<n)
    (g : outer215 B D h u Z) (hp : 0≤H) {x : X} (q : reads215 B u x H)
    (e : MarkLayout k d) (σ : Sh) (c : C₂) :
    Real.sqrt n*size193 σ B h e c (tensor214 D x)≤‖D‖^d*(Z*H) := by
  have sn : 0<Real.sqrt n := by positivity
  have vp : 0<Real.sqrt V := Real.sqrt_pos_of_pos slab_volume_pos
  rw [←le_div_iff₀' sn,size193,div_le_iff₀ vp,mul_div_assoc,mul_div_assoc,mul_assoc,mul_assoc Z]
  exact g.full e x (mul_nonneg (div_nonneg hp sn.le) vp.le)
    (fun τ b => (div_le_iff₀ vp).mp ((le_div_iff₀' sn).mpr (q e τ b))) σ c

theorem read_average215 (B : Mat) (hn : 0<n) (h : ℝ) (σ : Sh) (c : C₂) (e : MarkLayout k d)
    {x : ℝ → X} (cx : Continuous x) {b : ℝ → ℝ} (ib : Integrable b μ)
    (q : ∀ t ∈ Icc (0:ℝ) R,Real.sqrt n*size193 σ B h e c (x t)≤b t) :
    Real.sqrt n*size193 σ B h e c (∫ t,x t ∂μ)≤∫ t,b t ∂μ := by
  have sn : 0<Real.sqrt n := by positivity
  have g := read_lone215 B h σ c e cx (w:=fun _ => 1) continuous_const
    (ib.div_const (Real.sqrt n)) (fun t ht => by
      rw [abs_one,one_mul]; exact (le_div_iff₀' sn).mpr (q t ht))
  simpa only [one_smul,integral_div] using (le_div_iff₀' sn).mp
    (by simpa only [integral_div] using g : size193 σ B h e c (∫ t,(1:ℝ) • x t ∂μ)≤
      (∫ t,b t ∂μ)/Real.sqrt n)

end
end SlabHeat3D.EulerSum
