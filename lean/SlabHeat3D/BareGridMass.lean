import SlabHeat3D.BareSpatialPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

/-- Retain both site labels when using the four-line comparison of R5. -/
def bareGridBoard (X : ℝ) (f : Fn) (z : I × I) :=
  bareGridLine X f (-z.1+z.2)

/-- Parseval in the column displacement at fixed row. The bound
depends on the symbol on the frozen slice alone. -/
theorem bare_grid_mass {f : Fn} {K : ℝ} (b : ∀ k : SlabWave,‖f (X,k)‖≤K) (x : I) :
    (∑ y : I,‖bareGridBoard X f (x,y)‖^2)≤K^2 := by
  have v : (Fintype.card (SlabGrid n M):ℝ)=V := by
    rw [Fintype.card_prod,ZMod.card,card_face,slabVolume,area]
    push_cast
    ring
  have u (k : SlabGrid n M) : ‖slabChar k x‖=1 := by
    have e : conj (slabChar k x)*slabChar k x=1 := by
      rw [slab_char_conj,←slab_char_add,neg_add_cancel]
      simp [slabChar,faceCharacter]
    rw [Complex.conj_mul'] at e
    have a : ‖slabChar k x‖^2=1 := by exact_mod_cast e
    nlinarith [norm_nonneg (slabChar k x)]
  apply le_of_mul_le_mul_left _ (slab_volume_pos (n:=n) (M:=M))
  change V*cMass (fun y => bareGridLine X f (-x+y))≤_
  rw [←slab_grid_energy,cMass]
  calc
    _ ≤ ∑ _ : SlabGrid n M,K^2 := by
      apply sum_le_sum
      intro k _
      rw [bare_line_transform,norm_mul,u,one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (b (gridPoint X (-k)).2) _
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,v]

theorem bare_grid_bounds {f : Fn} {K : ℝ} (p : 0≤K) (b : ∀ k : SlabWave,‖f (X,k)‖≤K) :
    (∀ z : I × I,‖bareGridBoard X f z‖≤K) ∧
    cLength (bareGridBoard (n:=n) (M:=M) X f)≤√V*K := by
  constructor
  · rintro ⟨x,y⟩
    apply le_of_sq_le_sq _ p
    exact (single_le_sum (f:=fun j => ‖bareGridBoard X f (x,j)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y)).trans (bare_grid_mass b x)
  · have v : (Fintype.card I:ℝ)=V := by
      rw [Fintype.card_prod,Fintype.card_fin,card_face,slabVolume,area]
      push_cast
      ring
    rw [cLength,cMass,Fintype.sum_prod_type]
    refine (Real.sqrt_le_sqrt (sum_le_sum (fun x _ => bare_grid_mass (M:=M) (n:=n) b x))).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul,v,Real.sqrt_mul (slab_volume_pos (n:=n) (M:=M)).le,
      Real.sqrt_sq p]

theorem bare_grid_comparison {f g : Fn} {K δ : ℝ} (p : 0≤K) (q : 0≤δ)
    (a : ∀ k : SlabWave,‖f (X,k)‖≤K) (b : ∀ k : SlabWave,‖g (X,k)‖≤K)
    (c : ∀ k : SlabWave,‖f (X,k)-g (X,k)‖≤δ) :
    SliceComparison K δ (bareGridBoard (n:=n) (M:=M) X f) (bareGridBoard X g) := by
  obtain ⟨r,s⟩ := bare_grid_bounds (n:=n) (M:=M) p a
  obtain ⟨t,u⟩ := bare_grid_bounds (n:=n) (M:=M) p b
  refine ⟨r,t,s,u,?_⟩
  have e : bareGridBoard X f-bareGridBoard X g=bareGridBoard (n:=n) (M:=M) X (f-g) := by
    funext z
    simp only [Pi.sub_apply,bareGridBoard,bareGridLine,mul_sub,sum_sub_distrib,sub_div]
  rw [e]
  exact (bare_grid_bounds (f:=f-g) q c).2

end
end SlabHeat3D
