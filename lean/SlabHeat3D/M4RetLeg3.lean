import SlabHeat3D.M4RetTriRate
import SlabHeat3D.M4RetFric

/-!
# M4, le:dir-return: the weighted periodic legs and their grid triple convolution

The weighted periodic leg `S_{per}P(t)=polMat(σ)perMat(t)` acts on the eigenbasis by
`σ_s(k)e^{isΩt}` (`legE_left`), and its position line is the sampled weighted link
`wlk g t=\frac12∑_sg_se^{isΩt}/Ω²` (`gl_leg`). The lattice triple sum of three averaged links
is the average of the eight signed triple sums (`triSum_avg`), so the grid triple convolution
of three weighted legs is `\frac18∑_σhWS`-close at the rate of `triG_rate` (`legTri_rate`).
-/

namespace SlabHeat3D
open Finset MeasureTheory Matrix EulerSum FiniteMin ProdBasis FejerHolder
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The weighted periodic leg `S_{per}P(t)`. -/
def legE (ν : ℝ) (g : Bool → SlabWave → ℂ) (t : ℝ) : Matrix J J ℝ :=
  polMat (sampleC (n:=n) (M:=M) g)*perMat ν n M t

/-- Its eigenvalues `σ_s(k)e^{iλt}`. -/
def legMu (ν : ℝ) (g : Bool → SlabWave → ℂ) (t : ℝ) (β : SlabGrid n M × Bool) : ℂ :=
  sampleC g β*Complex.exp (Complex.I*lam (n:=n) (M:=M) ν β*t)

theorem legE_left {ν : ℝ} (hν : 0<ν) {g : Bool → SlabWave → ℂ} (hg : ∀ s k,g (!s) (-k)=conj (g s k)) (t : ℝ) :
    LeftEig pe (legE (n:=n) (M:=M) ν g t) (legMu ν g t) :=
  leftEig_mul (polMat_left (sampleC_flip hg)) (perMat_left hν t)

theorem gl_leg {ν : ℝ} (g : Bool → SlabWave → ℂ) (t : ℝ) (z : I) :
    gl ν (legMu ν g t) z=bareGridLine 0 (wlk ν g t) z := by
  simp only [gl,bareGridLine]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  congr 1
  simp only [Fintype.sum_bool,legMu,sampleC,lam,wlk,sAmp,waveSign,if_true,Bool.false_eq_true,if_false]
  have e : gwv k=(gridPoint 0 k).2 := rfl
  have e2 : bareFrequency ν (gridPoint 0 k)=bareFrequency ν (0,(gridPoint 0 k).2) := rfl
  rw [e,← e2]
  push_cast
  ring_nf

/-! ### Averaging the links -/

local notation "Fn" => PacketPoint → ℂ

theorem lc_avg {A B : Fn} (cA : Continuous fun k : SlabWave => A (0,k)) (cB : Continuous fun k : SlabWave => B (0,k))
    (h : RelativeStep) :
    localCoefficient (fun x => (A x+B x)/2) 0 h=(localCoefficient A 0 h+localCoefficient B 0 h)/2 := by
  have ci : ∀ F : Fn,(Continuous fun k : SlabWave => F (0,k)) →
      Integrable (fun k => F (0,k)*conj (stepWave h k)) waveLaw := fun F c =>
    (c.mul (Complex.continuous_conj.comp (by unfold stepWave; fun_prop))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [localCoefficient]
  have e : ∀ k : SlabWave,(A (0,k)+B (0,k))/2*conj (stepWave h k)=
      (1/2:ℂ)*(A (0,k)*conj (stepWave h k))+(1/2:ℂ)*(B (0,k)*conj (stepWave h k)) := fun k => by ring
  simp only [e]
  rw [integral_add ((ci A cA).const_mul _) ((ci B cB).const_mul _),integral_const_mul,integral_const_mul]
  ring

/-- **The triple sum of averaged links is the average of the eight signed triple sums.** -/
theorem triSum_avg {A : Fin 3 → Bool → Fn} {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ l b,Continuous fun k : SlabWave => A l b (0,k)) (hb : ∀ l b k,‖A l b (0,k)‖ ≤ K) (q : SlabWave) :
    triSum (fun x => (A 0 true x+A 0 false x)/2) (fun x => (A 1 true x+A 1 false x)/2)
        (fun x => (A 2 true x+A 2 false x)/2) q=
      (1/8)*∑ σ : Bool × Bool × Bool,triSum (A 0 σ.1) (A 1 σ.2.1) (A 2 σ.2.2) q := by
  have hs : ∀ σ : Bool × Bool × Bool,Summable fun h : RelativeStep =>
      (1/8:ℂ)*(stepWave (-h) q*(localCoefficient (A 0 σ.1) 0 h*localCoefficient (A 1 σ.2.1) 0 h*
        localCoefficient (A 2 σ.2.2) 0 h)) := fun σ =>
    (tri_summable (hc 0 σ.1) (hc 1 σ.2.1) hK hK (hb 0 σ.1) (hb 1 σ.2.1) hK
      (coeff_bound205 (hc 2 σ.2.2) hK (hb 2 σ.2.2)) q).mul_left _
  simp only [triSum,mul_sum,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun σ _ => hs σ]
  congr 1; funext h
  simp only [lc_avg (hc _ true) (hc _ false),Fintype.sum_prod_type,Fintype.sum_bool]
  ring

/-- The weighted link is the average of the two signed links. -/
theorem wlk_avg {ν : ℝ} (g : Bool → SlabWave → ℂ) (t : ℝ) :
    wlk ν g t=fun x => (slink ν true (g true) t x+slink ν false (g false) t x)/2 := rfl

/-- **The grid triple convolution of three weighted periodic legs against the continuum signed
symbols**, uniformly in the grid point, for weights bounded by `G` and `1/4`-Hölder with `L_g`. -/
theorem legTri_rate {ν : ℝ} (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℂ} {G Lg : ℝ} (hG : 0 ≤ G) (hLg : 0 ≤ Lg)
    (hc : ∀ l b,Continuous (g l b)) (hgb : ∀ l b k,‖g l b k‖ ≤ G)
    (hL : ∀ l b x y,‖g l b x-g l b y‖ ≤ Lg*(ch3 x y)^(1/4:ℝ)) (t : ℝ) {N : ℕ} (hn : 2*N<n+1) (hM : 2*N<M)
    (k : SlabGrid n M) :
    ‖triG ν (fun l => legMu ν (g l) t) k-(1/8)*∑ σ : Bool × Bool × Bool,
        triSum (slink ν σ.1 (g 0 σ.1) t) (slink ν σ.2.1 (g 1 σ.2.1) t) (slink ν σ.2.2 (g 2 σ.2.2) t) (-gwv k)‖ ≤
      (1/6)*(2*(3*(G*(6*(|t|/ν^2+2/ν^3)/ν)+Lg*(1/ν^2))*(12/((N:ℝ)+1))^(1/4:ℝ))*(4*(3*(G*(1/ν^2)))^2)) := by
  have r := triG_rate (ν:=ν) (fun l => legMu ν (g l) t) (f:=fun l => wlk ν (g l) t)
    (fun l z => gl_leg (g l) t z) (by positivity : (0:ℝ) ≤ G*(1/ν^2))
    (by positivity : (0:ℝ) ≤ G*(6*(|t|/ν^2+2/ν^3)/ν)+Lg*(1/ν^2))
    (fun l => (wlk_cont p (hc l)).comp (Continuous.prodMk continuous_const continuous_id))
    (fun l k => wlk_bound p (hgb l) t k) (fun l x y => wlk_holder p hG (hgb l) (hL l) t x y) hn hM k
  have e : triSum (wlk ν (g 0) t) (wlk ν (g 1) t) (wlk ν (g 2) t) (-(gridPoint 0 k).2)=
      (1/8)*∑ σ : Bool × Bool × Bool,
        triSum (slink ν σ.1 (g 0 σ.1) t) (slink ν σ.2.1 (g 1 σ.2.1) t) (slink ν σ.2.2 (g 2 σ.2.2) t) (-gwv k) := by
    simp only [wlk_avg]
    have := triSum_avg (A:=fun l b => slink ν b (g l b) t) (by positivity : (0:ℝ) ≤ G*(1/ν^2))
      (fun l b => (slink_cont p (hc l b) b).comp (Continuous.prodMk continuous_const continuous_id))
      (fun l b k => slink_bound p (hgb l b) b t k) (-(gridPoint 0 k).2)
    exact this
  rw [e] at r
  exact r

end
end SlabHeat3D
