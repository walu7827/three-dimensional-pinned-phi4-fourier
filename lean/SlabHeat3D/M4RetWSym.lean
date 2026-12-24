import SlabHeat3D.M4RetSign3
import SlabHeat3D.M4DSymbol
import SlabHeat3D.BareTimeTail

/-!
# M4: the weighted return symbol and its real part

directional.tex, end of the proof of le:dir-return. Each weighted leg carries
`∑_σa_σe^{iσtΩ}/(2Ω²)`, so the cube is `\frac18` of the sum over the eight sign triples of the
three-weight convolutions `h^σ_t` (`hT`). The cut weighted symbol is
`ρ^T_s(k)=3∫_0^T\frac18∑_σh^σ_t(k)e^{-isΩt}dt` (`retSym`), and its real part at `s=-` converges
to `\mathcal J=∑_σL^σ` (`JS`, the continuous representative of eq:dir-J by `LT_test`) with the
rate `(1+T)^{-1/6}` of the dispersive tail (`retSym_tail`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real ComplexConjugate
variable {ν : ℝ} (p : 0<ν)

/-- The complexified real weight. -/
def rcw (g : SlabWave → ℝ) : SlabWave → ℂ := fun x => (g x:ℂ)

/-- The three-weight convolution for the sign triple `σ`; `g i b` is the weight of leg `i` on the
amplitude `e^{iσ_btΩ}/Ω²`. -/
def hWS (ν : ℝ) (g : Fin 3 → Bool → SlabWave → ℝ) (σ : Bool × Bool × Bool) (t : ℝ) (k : SlabWave) : ℂ :=
  hT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1)) (rcw (g 2 σ.2.2)) t k

/-- **The cut weighted symbol** `ρ^T_s=\frac38∑_σ∫_0^Th^σ_te^{-isΩt}dt`. -/
def retSym (ν : ℝ) (g : Fin 3 → Bool → SlabWave → ℝ) (T : ℝ) (s : Bool) (k : SlabWave) : ℂ :=
  (3/8:ℂ)*∑ σ : Bool × Bool × Bool,∫ t in (0)..T,hWS ν g σ t k*Complex.exp (lineRate (om ν k) s*t)

/-- **The continuous representative of eq:dir-J**, `\mathcal J=∑_σL^σ`. -/
def JS (ν : ℝ) (g : Fin 3 → Bool → SlabWave → ℝ) (k : SlabWave) : ℂ :=
  ∑ σ : Bool × Bool × Bool,LT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1)) (rcw (g 2 σ.2.2)) k

/-- The standing assumptions on the weights: continuous, bounded, and the third leg dispersive. -/
structure WtOK (ν : ℝ) (g : Fin 3 → Bool → SlabWave → ℝ) (G : ℝ) : Prop where
  nonneg : 0 ≤ G
  cont : ∀ i b,Continuous (g i b)
  bound : ∀ i b k,|g i b k| ≤ G
  decay : ∀ b,LegDecay ν b (rcw (g 2 b))

theorem rcw_cont {g : SlabWave → ℝ} (c : Continuous g) : Continuous (rcw g) := Complex.continuous_ofReal.comp c

theorem rcw_bound {g : SlabWave → ℝ} {G : ℝ} (b : ∀ k,|g k| ≤ G) : ∀ k,‖rcw g k‖ ≤ G := cbd b

include p in
theorem hWS_decay {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G) (σ : Bool × Bool × Bool) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0 ≤ t → ∀ k,‖hWS ν g σ t k‖ ≤ C*(1+t)^(-(7:ℝ)/6) :=
  hT_decay p (rcw_cont (w.cont 0 σ.1)) (rcw_cont (w.cont 1 σ.2.1)) w.nonneg w.nonneg
    (rcw_bound (w.bound 0 σ.1)) (rcw_bound (w.bound 1 σ.2.1)) (w.decay σ.2.2)

include p in
theorem hWS_cont {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G) (σ : Bool × Bool × Bool) :
    Continuous fun x : ℝ × SlabWave => hWS ν g σ x.1 x.2 :=
  hT_cont p (rcw_cont (w.cont 0 σ.1)) (rcw_cont (w.cont 1 σ.2.1)) (rcw_cont (w.cont 2 σ.2.2)) w.nonneg w.nonneg
    w.nonneg (rcw_bound (w.bound 0 σ.1)) (rcw_bound (w.bound 1 σ.2.1)) (rcw_bound (w.bound 2 σ.2.2))

theorem lineRate_false (w t : ℝ) : Complex.exp (lineRate w false*t)=Complex.exp ((t*w:ℝ)*Complex.I) := by
  unfold lineRate; congr 1; simp [waveSign]; ring

include p in
/-- **The real part of the cut weighted symbol tends to `\mathcal J`**:
`|\mathrm{Re}ρ^T_-(k)-\mathcal J(k)|≤D(1+T)^{-1/6}`. -/
theorem retSym_tail {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ T : ℝ,0 ≤ T → ∀ k,|(retSym ν g T false k).re-(JS ν g k).re| ≤ D*(1+T)^(-(1:ℝ)/6) := by
  choose C hC hd using hWS_decay p w
  refine ⟨(3/8)*∑ σ,C σ*6,mul_nonneg (by norm_num) (sum_nonneg fun σ _ => by linarith [hC σ]),fun T hT k => ?_⟩
  have key : ∀ σ : Bool × Bool × Bool,
      |((∫ t in (0)..T,hWS ν g σ t k*Complex.exp (lineRate (om ν k) false*t))).re-
        (∫ t in Ioi (0:ℝ),oscT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1)) (rcw (g 2 σ.2.2)) t k).re| ≤
        C σ*(6*(1+T)^(-(1:ℝ)/6)) := by
    intro σ
    set W : ℝ → ℂ := fun t => hWS ν g σ t k*Complex.exp (lineRate (om ν k) false*t)
    have cW : Continuous W := ((hWS_cont p w σ).comp (Continuous.prodMk continuous_id continuous_const)).mul (by
      unfold lineRate; fun_prop)
    have tl := bare_time_tail (W:=W) (K:=C σ) hT (fun m => cW.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (fun t ht => by
        have hu : ‖Complex.exp (lineRate (om ν k) false*t)‖=1 := by
          rw [lineRate_false,Complex.norm_exp_ofReal_mul_I]
        simp only [W,norm_mul,hu,mul_one]; exact hd σ t ht k)
    have e1 : (∫ t in Ioi (0:ℝ),oscT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1)) (rcw (g 2 σ.2.2)) t k)=
        ((∫ t in Ioi (0:ℝ),W t).re:ℂ) := by
      have h1 : (∫ t in Ioi (0:ℝ),W t).re=∫ t in Ioi (0:ℝ),(W t).re := (integral_re tl.1).symm
      rw [h1,← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [oscT,W,hWS,lineRate_false,om]
      congr 2; ring
    rw [e1,Complex.ofReal_re,intervalIntegral.integral_of_le hT,abs_sub_comm,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans tl.2
  have e : (retSym ν g T false k).re-(JS ν g k).re=
      (3/8)*∑ σ : Bool × Bool × Bool,(((∫ t in (0)..T,hWS ν g σ t k*Complex.exp (lineRate (om ν k) false*t))).re-
        (∫ t in Ioi (0:ℝ),oscT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1)) (rcw (g 2 σ.2.2)) t k).re) := by
    have q : ∀ z : ℂ,((3/8:ℂ)*z).re=(3/8)*z.re := fun z => by
      rw [Complex.mul_re]; norm_num
    simp only [retSym,JS,LT,mul_sum,Complex.re_sum,q,← sum_sub_distrib,← mul_sub]
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/8),mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)) (by norm_num)
  calc _ ≤ C σ*(6*(1+T)^(-(1:ℝ)/6)) := key σ
    _ = _ := by ring

end
end SlabHeat3D.EulerSum
