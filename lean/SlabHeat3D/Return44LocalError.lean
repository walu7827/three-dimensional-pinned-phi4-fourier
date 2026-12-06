import SlabHeat3D.Return44LocalSum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Root" => Matrix S S ℝ
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192

open Fin.CommRing
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)

local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
variable {ν ℓ L : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
  (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

def localError44 (ν ε L η t δ : ℝ) (V : Root) (A : Quad) (Z : Ph → ℂ) : Prop :=
  let F := output44 V A t
  (∀ x,Z (slabReflection x)= -Z x) ∧
  slabPower (referenceGibbs V) (F-Z)<δ ∧
  slabPower (gibbs n M ν 1 ε) (F-Z)<δ ∧
  ‖sourceRead ν 1 ε (L*n) (η/n) F-sourceRead ν 1 ε (L*n) (η/n) Z‖<δ

include scale

/-- Split the row tolerance between finite translation approximation
and seam deletion. The radius and the entire diagram list are chosen
before the size limit. The (120) error uses the pre-expansion bound. -/
theorem local44_small (hm : Tendsto m atTop atTop) (hl : 0≤L) (η : ℝ)
    (s : ∀ n,3*ε n<ν^4) {A : ∀ n,Sqₙ n} {K : ℝ} (f : Finite44 A K)
    (odd : ∀ n i j,A n (packetMirror i) (packetMirror j)= -A n i j)
    {t δ : ℝ} (ht : 0≤t) (hd : 0<δ) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Pattern44) (r : ℕ) (B : ℝ),
      PatternFamily44 u r B ∧ ∀ᶠ n in atTop,
        localError44 ν (ε n) L η t δ (W n (s n)) (A n) (localSum44 u r (W n (s n))) := by
  let C := rowBound44 ν K
  obtain ⟨d,h,harm,lim⟩ := small44_error (flight_coupling_limits a scale).1 ν C L hd
  obtain ⟨R,Q,g,w⟩ := finite44_rows p a s scale f ht (half_pos h)
  obtain ⟨ι,k,u,e⟩ := physical44_expand hm g
  letI := k
  obtain ⟨r,B,b⟩ := patternFamily44_exists u
  refine ⟨ι,k,u,r,B,b,?_⟩
  filter_upwards [w,lim,cut44_small hm r C (half_pos h),eventually_gt_atTop 0] with n y l z hn
  have x := fun j => cut44_approx (y.1 j) r z
  have c := widen44 y.2 le_rfl (half_le_self h.le)
  have pow := approximation44_power p (a n) (s n) (odd n) t x c
  have src := approximation44_source p (a n) (s n) (odd n) t x c hn
    (by positivity : 0≤L*n) (η/n)
  rw [localSum44_eq u r _ _ _ (e r n)]
  refine ⟨odd44_test p (a n) (s n) (odd44_flip _),pow.1.trans_lt harm,
    pow.2.trans_lt l.1,?_⟩
  exact src.trans_lt ((mul_le_mul_of_nonneg_right
    (short_window_rate (ξ:=η/n) n hl (a n)).1 (Real.sqrt_nonneg _)).trans_lt l.2)

end
end SlabHeat3D.EulerSum
