import SlabHeat3D.BareGridMass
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

def bareGridFour (X : ℝ) (a b c d : Fn) (n M : ℕ) [NeZero M] :=
  fourMean (n:=n) (M:=M) (bareGridBoard X a) (bareGridBoard X b)
    (bareGridBoard X c) (bareGridBoard X d)

theorem bare_grid_four_sum (a b c d : Fn) :
    bareGridFour X a b c d n M=∑ z : I,
      bareGridLine X a z*bareGridLine X b z*bareGridLine X c z*bareGridLine X d z := by
  rw [bareGridFour,fourMean,Fintype.sum_prod_type]
  exact bare_origin_sum (fun z => bareGridLine X a z*bareGridLine X b z*
    bareGridLine X c z*bareGridLine X d z)

theorem bare_grid_four_bound {a b c d : Fn} {K : ℝ} (p : 0≤K)
    (ha : ∀ k : SlabWave,‖a (X,k)‖≤K) (hb : ∀ k : SlabWave,‖b (X,k)‖≤K)
    (hc : ∀ k : SlabWave,‖c (X,k)‖≤K) (hd : ∀ k : SlabWave,‖d (X,k)‖≤K) :
    ‖bareGridFour X a b c d n M‖≤4*(K^3*K) := by
  have z (f : Fn) (h : ∀ k : SlabWave,‖f (X,k)‖≤K) :=
    bare_grid_comparison (n:=n) (M:=M) (g:=0) p p h (fun _ => by simpa using p)
      (by simpa using h)
  have e : bareGridBoard (n:=n) (M:=M) X 0=0 := by
    funext y
    simp [bareGridBoard,bareGridLine]
  have t := four_mean_difference (z a ha) (z b hb) (z c hc) (z d hd)
  rw [e,show fourMean (n:=n) (M:=M) 0 0 0 0=0 by simp [fourMean],sub_zero] at t
  exact t

/-- A scalar finite translation on the frozen slice, stored in a
single block so R5's already proved four-row limit applies. -/
def bareScalarBlock (P : SpatialPolynomial) (z : PacketPoint) :=
  spatialSymbol P z false false

theorem bare_scalar_fixed (P : SpatialPolynomial) (x y : ℝ) (k : SlabWave) :
    bareScalarBlock P (x,k)=bareScalarBlock P (y,k) := by
  simp only [bareScalarBlock,spatialSymbol,slabSymbol,modeSymbol,modeValue,P.fixed]

theorem bare_scalar_board (P : SpatialPolynomial) (x y : I) :
    bareGridBoard X (bareScalarBlock P) (x,y)=
      P.matrix (energyIndex false x) (energyIndex false y) := by
  have h : BareGridAction 0 (P.matrix : Matrix (SlabCoord I) (SlabCoord I) ℂ)
      (spatialSymbol P) := spatial_grid P
  rw [bare_action_entry h,bareGridBoard,bareGridLine,bareGridLine]
  congr 1
  apply sum_congr rfl
  intro k _
  exact congrArg _ (bare_scalar_fixed P X 0 (gridPoint X k).2)

theorem bare_scalar_four_limit (hm : Tendsto m atTop atTop) (a b c d : SpatialPolynomial) (X : ℝ) :
    Tendsto (fun n => bareGridFour X (bareScalarBlock a) (bareScalarBlock b)
      (bareScalarBlock c) (bareScalarBlock d) n (m n)) atTop
      (𝓝 (localFour (bareScalarBlock a) (bareScalarBlock b) (bareScalarBlock c) (bareScalarBlock d) X)) := by
  have r (P : SpatialPolynomial) : HasRows (m:=m)
      (fun _ x y => bareGridBoard X (bareScalarBlock P) (x,y)) (bareScalarBlock P) := by
    simp_rw [bare_scalar_board]
    exact spatial_blocks P false false
  have t := (four_rows_limit hm (r a) (r b) (r c) (r d)).2
  have e (P : SpatialPolynomial) (y : ℝ) (h : RelativeStep) :
      localCoefficient (bareScalarBlock P) y h=localCoefficient (bareScalarBlock P) X h := by
    simp_rw [localCoefficient,bare_scalar_fixed P y X]
  have u (y : ℝ) : localFour (bareScalarBlock a) (bareScalarBlock b) (bareScalarBlock c)
      (bareScalarBlock d) y=localFour (bareScalarBlock a) (bareScalarBlock b) (bareScalarBlock c)
        (bareScalarBlock d) X := by
    simp only [localFour,e a y,e b y,e c y,e d y]
  rw [funext u,intervalIntegral.integral_const,sub_zero,one_smul] at t
  exact t

end
end SlabHeat3D
