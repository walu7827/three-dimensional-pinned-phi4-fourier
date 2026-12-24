import SlabHeat3D.M4RetJFib
import SlabHeat3D.M4RetWSym

/-!
# M4: eq:dir-J, the readout symbol on the fibre measures

directional.tex, le:dir-return: "removing the width as in Lemma le:lambda gives eq:dir-J". The
continuous representative `\mathcal J=∑_σL^σ` of the readout (`JS`) is, at every outer wave, the
sum over the three resonant patterns of the fibre integrals of the leg weights read in the closed
coordinates of the pattern (`JS_fib`): `∫f\,L^σ` is the pattern side (`LT_test`, zero off the
three patterns), and `repH_all` represents the same side by the fibre integral.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192

open scoped Real ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)

/-- The leg weights of one sign triple in the closed coordinates `q` of its pattern. -/
def patH (g : Fin 3 → Bool → SlabWave → ℝ) (b1 b2 b3 : Bool) (q : FreeWaves) : ℝ :=
  g 0 b1 q.2.1*g 1 b2 q.2.2*g 2 b3 (lastWave q)

theorem patH_cont {g : Fin 3 → Bool → SlabWave → ℝ} (cg : ∀ i b,Continuous (g i b)) (b1 b2 b3 : Bool) :
    Continuous (patH g b1 b2 b3) := by
  unfold patH lastWave
  exact (((cg 0 b1).comp continuous_snd.fst).mul ((cg 1 b2).comp continuous_snd.snd)).mul
    ((cg 2 b3).comp (continuous_fst.add (continuous_snd.fst.add continuous_snd.snd)).neg)

theorem wT_patH (f : SlabWave → ℝ) (g : Fin 3 → Bool → SlabWave → ℝ) (b1 b2 b3 : Bool) (q : FreeWaves) :
    (wT ν f (g 0 b1) (g 1 b2) (g 2 b3) q:ℂ)=wW ν (fun q => (f q.1:ℂ)*(patH g b1 b2 b3 q:ℂ)) q := by
  have e : (fun q : FreeWaves => (f q.1:ℂ)*(patH g b1 b2 b3 q:ℂ))=fun q => ((f q.1*patH g b1 b2 b3 q:ℝ):ℂ) :=
    funext fun q => by push_cast; ring
  rw [e,wW_real]
  simp only [wT,patH]
  congr 1; ring

/-- **The readout symbol on the fibre measures**: `\mathrm{Re}\,\mathcal J(k_0)=∑_P∫H_P(k_0,x)\,dν^P_{k_0}`. -/
theorem JS_fib {g : Fin 3 → Bool → SlabWave → ℝ} {G : ℝ} (w : WtOK ν g G) (k0 : SlabWave) :
    (JS ν g k0).re=fibInt p true false hb1 (patH g true false false) k0+
      fibInt p false true hb2 (patH g false true false) k0+fibInt p false false hb3 (patH g false false true) k0 := by
  have cg := w.cont
  have bd := w.bound
  have pG := w.nonneg
  have r1 := repH_all p hb1 ⟨_,patH_cont cg true false false⟩
  have r2 := repH_all p hb2 ⟨_,patH_cont cg false true false⟩
  have r3 := repH_all p hb3 ⟨_,patH_cont cg false false true⟩
  simp only [ContinuousMap.coe_mk] at r1 r2 r3
  have cL : ∀ σ : Bool × Bool × Bool,Continuous (LT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1))
      (rcw (g 2 σ.2.2))) := fun σ =>
    LT_cont p (Complex.continuous_ofReal.comp (cg 0 σ.1)) (Complex.continuous_ofReal.comp (cg 1 σ.2.1))
      (Complex.continuous_ofReal.comp (cg 2 σ.2.2)) pG pG pG (cbd (bd 0 σ.1)) (cbd (bd 1 σ.2.1))
      (cbd (bd 2 σ.2.2)) (w.decay σ.2.2)
  have cJ : Continuous fun k => (JS ν g k).re := by
    unfold JS
    exact Complex.continuous_re.comp (continuous_finset_sum _ fun σ _ => cL σ)
  set L : SlabWave → ℝ := fun k => (JS ν g k).re-(fibInt p true false hb1 (patH g true false false) k+
      fibInt p false true hb2 (patH g false true false) k+fibInt p false false hb3 (patH g false false true) k)
  have cLL : Continuous L := cJ.sub ((r1.1.add r2.1).add r3.1)
  have z := zero_of_tests cLL fun f cf => by
    have i : ∀ {M : SlabWave → ℝ},Continuous M → Integrable (fun k => f k*M k) waveLaw := fun hM =>
      (cf.mul hM).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have cf' := Complex.continuous_ofReal.comp cf
    have iC : ∀ σ : Bool × Bool × Bool,Integrable (fun k => (f k:ℂ)*LT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1))
        (rcw (g 1 σ.2.1)) (rcw (g 2 σ.2.2)) k) waveLaw := fun σ =>
      (cf'.mul (cL σ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hJ : (∫ k,f k*(JS ν g k).re ∂waveLaw)=
        (∑ σ : Bool × Bool × Bool,∫ k,(f k:ℂ)*LT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1))
          (rcw (g 2 σ.2.2)) k ∂waveLaw).re := by
      rw [← integral_finset_sum _ fun σ _ => iC σ]
      have iJ : Integrable (fun k => (f k:ℂ)*JS ν g k) waveLaw :=
        (cf'.mul (by unfold JS; exact continuous_finset_sum _ fun σ _ => cL σ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc (∫ k,f k*(JS ν g k).re ∂waveLaw)=∫ k,((f k:ℂ)*JS ν g k).re ∂waveLaw :=
            integral_congr_ae (ae_of_all _ fun k => by simp)
        _=(∫ k,(f k:ℂ)*JS ν g k ∂waveLaw).re := integral_re iJ
        _=_ := by congr 2; funext k; simp only [JS,mul_sum]
    have hT : ∀ σ : Bool × Bool × Bool,(∫ k,(f k:ℂ)*LT ν σ.1 σ.2.1 σ.2.2 (rcw (g 0 σ.1)) (rcw (g 1 σ.2.1))
        (rcw (g 2 σ.2.2)) k ∂waveLaw)=(3*(π:ℂ)/8)*(onT σ.1 σ.2.1 σ.2.2*
          ∫ k,(wT ν f (g 0 σ.1) (g 1 σ.2.1) (g 2 σ.2.2) (patT3 σ.1 σ.2.1 σ.2.2 k):ℂ) ∂ρ) := fun σ =>
      LT_test p cf (cg 0 σ.1) (cg 1 σ.2.1) (cg 2 σ.2.2) pG pG pG (bd 0 σ.1) (bd 1 σ.2.1) (bd 2 σ.2.2)
        σ.1 σ.2.1 σ.2.2 (w.decay σ.2.2)
    have eP : ∀ b1 b2 b3 (P : FreeWaves → FreeWaves),
        (∫ k,(wT ν f (g 0 b1) (g 1 b2) (g 2 b3) (P k):ℂ) ∂ρ)=
          ∫ k,wW ν (fun q => (f q.1:ℂ)*(patH g b1 b2 b3 q:ℂ)) (P k) ∂ρ := fun b1 b2 b3 P => by
      congr 1; funext k; exact wT_patH f g b1 b2 b3 (P k)
    simp only [L]
    have e1 : (fun k => f k*((JS ν g k).re-(fibInt p true false hb1 (patH g true false false) k+
        fibInt p false true hb2 (patH g false true false) k+fibInt p false false hb3 (patH g false false true) k)))=
        fun k => f k*(JS ν g k).re-(f k*fibInt p true false hb1 (patH g true false false) k+
          f k*fibInt p false true hb2 (patH g false true false) k+
          f k*fibInt p false false hb3 (patH g false false true) k) := funext fun k => by ring
    have I12 : Integrable (fun k => f k*fibInt p true false hb1 (patH g true false false) k+
        f k*fibInt p false true hb2 (patH g false true false) k) waveLaw := (i r1.1).add (i r2.1)
    have I3 : Integrable (fun k => f k*fibInt p true false hb1 (patH g true false false) k+
        f k*fibInt p false true hb2 (patH g false true false) k+
        f k*fibInt p false false hb3 (patH g false false true) k) waveLaw := I12.add (i r3.1)
    rw [e1,integral_sub (i cJ) I3,integral_add I12 (i r3.1),
      integral_add (i r1.1) (i r2.1),r1.2 f cf,r2.2 f cf,r3.2 f cf,hJ]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,hT,onT]
    simp only [RH,eP]
    norm_num
    simp only [patT3,patT]
    ring
  have := congrFun z k0
  simp only [Pi.zero_apply,L] at this
  linarith

end
end SlabHeat3D.EulerSum
