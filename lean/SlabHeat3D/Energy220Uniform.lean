import SlabHeat3D.Energy220Return
import SlabHeat3D.Energy220Poly
import SlabHeat3D.Energy220Real
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)

local notation "J" => fun n => SlabCoord (Site n (m n))
local notation "Λ" => fun n => lossBoard220 (n:=n) (M:=m n) ν
local notation "L" => fun k : ℕ => ((k+1:ℕ):ℝ)
local notation "F" => fun k : ℕ => (Nat.factorial (k+1):ℝ)

include scale hd aspect in
theorem uniform_return220 (hb : 0<B) (k : ℕ) {b t : ℝ} (bp : 0≤b) (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ x : ComplexSlots (J n) (k+1),
      tensorEstimate201 (W n s) 0 x b →
      |energy220 x (slots203 x (ret218 (W n s) B))-energy220 x (slots203 x (Λ n))|≤t := by
  obtain ⟨c,cp,cz⟩ := symbol_bound206 (exchange_cont206 p) (exchange_real206 p)
  obtain ⟨d,dp,dr⟩ := symbol_bound206 (static_cont220 p) (static_real220 p)
  let g := c+d
  have gp : 0≤g := add_nonneg cp dp
  obtain ⟨v,vp,pay⟩ := tune220
    (4*F k*b*L k+2*(F k*(L k*(g*b))*(2*L k+1)+F k*b*(L k*g))) tp
  have z : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹*b) atTop (𝓝 0) := by
    simpa using (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.mul_const b
  filter_upwards [eventually_gt_atTop 0,z.eventually_le_const vp,uniform204 p 0 b 0 vp,
    board_limit205 p a scale hd aspect (show 0<2*B by positivity) 0 b vp,
    comm_limit207 (m:=m) p a scale 0 b vp,static_limit220 (m:=m) p a scale 0 b vp]
      with n hn small face bulk ze re s x hx
  have h : layerSize (harmonicAction (W n s) x)≤v :=
    le_trans (by simpa using hx.2) small
  have adj := adjoint_small220 p (a n) s hn x h (fun i => (face _ (a n) s k i x hx).le)
  exact (return_energy220 p (a n) s B x bp gp hx.1
    ((cz n (m n)).trans (le_add_of_nonneg_right dp))
    ((dr n (m n)).trans (le_add_of_nonneg_left cp)) h adj
    (fun i => (bulk s k i x hx).le) (fun i => (ze s k i x hx).le)
    (fun i => (re s k i x hx).le)).trans pay

include scale in
theorem uniform_poly220 (P Q : RealPoly211) {δ : ℝ}
    (approx : ∀ (n M : ℕ) [NeZero M],‖D206 ν-board211 P Q
      ((bareSpin ν : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ)‖≤δ)
    (k : ℕ) (b : ℝ) {t : ℝ} (tp : 0<t) :
    ∀ᶠ n in atTop,∀ s : 3*ε n<ν^4,∀ x : ComplexSlots (J n) (k+1),
      tensorEstimate201 (W n s) 0 x b →
      energy220 x (slots203 x (board211 P Q (energyDriftMatrix (W n s))ᵀ))≤
        -energy220 x (slots203 x (Λ n))+L k*δ*energy220 x x+t := by
  obtain ⟨v,vp,pay⟩ := tune220 (F k*b*L k) tp
  filter_upwards [transfer211 (m:=m) p a scale P Q 0 b vp] with n tr s x hx
  exact (poly_energy220 p (a n) s P Q x hx.1 (approx n (m n))
    (fun i => (tr s k i x hx).le)).trans (add_le_add le_rfl pay)

end
end SlabHeat3D.EulerSum
