import SlabHeat3D.M4Ret2WtH

/-!
# M4, le:dir-return second line: the weight family of the frozen form

The index of the frozen form `\sum_rφ_rP_r` of `S_0=1+τ(A_b+δ_b(B^{q})^TB^q)`: the identity piece
(`r=none`, weight `1`) and the pieces of `[b]` (`r=some(i,odd?)`, weights `Ω^2T_{E,i}` and
`-sΩT_{O,i}`). All weights satisfy `WtOK`, the Hölder bound and the symmetry `g(!s)(-k)=g(s)(k)`
of `ret2_fullF` with common constants (`gW_ok`).
-/

namespace SlabHeat3D
open Finset EulerSum
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- One weight with all properties used in `ret2_fullF`. -/
structure WtP (ν : ℝ) (g : Bool → SlabWave → ℝ) (G Lg : ℝ) : Prop where
  cont : ∀ b,Continuous (g b)
  bound : ∀ b k,|g b k| ≤ G
  decay : ∀ b,LegDecay ν b (rcw (g b))
  hold : ∀ b x y,|g b x-g b y| ≤ Lg*(FejerHolder.ch3 x y)^(1/4:ℝ)
  sym : ∀ s k,g (!s) (-k)=g s k

theorem wtp_mono {ν G G' Lg Lg' : ℝ} {g : Bool → SlabWave → ℝ} (h : WtP ν g G Lg) (hG : G ≤ G')
    (hL : Lg ≤ Lg') : WtP ν g G' Lg' :=
  ⟨h.cont,fun b k => (h.bound b k).trans hG,h.decay,fun b x y => (h.hold b x y).trans
    (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (ch3_nonneg' x y) _)),h.sym⟩

theorem wtp_one {ν : ℝ} (hν : 0<ν) : WtP ν (fun _ _ => 1) 1 0 :=
  ⟨fun _ => continuous_const,fun _ _ => by simp,fun b => legDecay_one hν b,fun _ _ _ => by simp,
    fun _ _ => rfl⟩

theorem pw_abs {T : SlabWave → ℝ} (hT : PWSum T) : ∃ B,∀ k,|T k| ≤ B := by
  obtain ⟨N,hN⟩ := frep_pw hT
  exact ⟨N,fun k => by have := frep_bound hN k; rwa [Complex.norm_real,Real.norm_eq_abs] at this⟩

theorem wtp_even {ν : ℝ} (hν : 0<ν) {T : SlabWave → ℝ} (hT : PWSum T) (hc : Continuous T)
    (he : ∀ k,T (-k)=T k) : ∃ G Lg,WtP ν (fun _ k => om ν k^2*T k) G Lg := by
  obtain ⟨B,hB⟩ := pw_abs hT
  obtain ⟨L,-,hL⟩ := holder_even (ν:=ν) hT
  exact ⟨_,L,⟨fun _ => ((om_cont ν).pow 2).mul hc,fun _ k => bound_even hB k,
    fun b => legDecay_even hν hT b,fun _ => hL,fun _ k => sym_even he k⟩⟩

theorem wtp_odd {ν : ℝ} (hν : 0<ν) {T : SlabWave → ℝ} (hT : PWSum T) (hc : Continuous T)
    (ho : ∀ k,T (-k)=-T k) : ∃ G Lg,WtP ν (fun s k => -(waveSign s*om ν k*T k)) G Lg := by
  obtain ⟨B,hB⟩ := pw_abs hT
  choose L _ hL using fun s => holder_odd hν hT s
  refine ⟨_,L true+L false,⟨fun s => ((continuous_const.mul (om_cont ν)).mul hc).neg,
    fun s k => bound_odd hB s k,fun b => legDecay_odd hν hT b b,fun s x y => (hL s x y).trans ?_,
    fun s k => sym_odd ho s k⟩⟩
  have := Real.rpow_nonneg (ch3_nonneg' x y) (1/4:ℝ)
  have a := ‹∀ s,0 ≤ L s› true; have b := ‹∀ s,0 ≤ L s› false
  refine mul_le_mul_of_nonneg_right ?_ this
  cases s <;> linarith

/-- Common constants for a finite family. -/
theorem wtp_family {ν : ℝ} {κ : Type} [Fintype κ] {g : κ → Bool → SlabWave → ℝ}
    (h : ∀ r,∃ G Lg,WtP ν (g r) G Lg) : ∃ G Lg,0 ≤ G ∧ 0 ≤ Lg ∧ ∀ r,WtP ν (g r) G Lg := by
  classical
  choose G Lg hW using h
  refine ⟨∑ r,|G r|,∑ r,|Lg r|,sum_nonneg fun _ _ => abs_nonneg _,sum_nonneg fun _ _ => abs_nonneg _,
    fun r => wtp_mono (hW r) ((le_abs_self _).trans (single_le_sum (f:=fun r => |G r|)
      (fun _ _ => abs_nonneg _) (mem_univ r))) ((le_abs_self _).trans (single_le_sum
      (f:=fun r => |Lg r|) (fun _ _ => abs_nonneg _) (mem_univ r)))⟩

variable {ι : Type}

/-- **The weights of the frozen form**: `1` and the factors of `[b]`. -/
def gW (ν : ℝ) (S : Finset ι) (TE TO : ι → SlabWave → ℝ) : Option ({i // i ∈ S} × Bool) → Bool → SlabWave → ℝ
  | none => fun _ _ => 1
  | some p => aB ν S TE TO p

/-- **The hypotheses on the weights in `ret2_fullF`.** -/
theorem gW_ok {ν : ℝ} (hν : 0<ν) (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k) :
    ∃ G Lg,0 ≤ G ∧ 0 ≤ Lg ∧
      (∀ r : Fin 3 → Option ({i // i ∈ S} × Bool),WtOK ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) G) ∧
      (∀ r b x y,|gW ν S (fun i => TE i) (fun i => TO i) r b x-gW ν S (fun i => TE i) (fun i => TO i) r b y| ≤
        Lg*(FejerHolder.ch3 x y)^(1/4:ℝ)) ∧
      (∀ r s k,gW ν S (fun i => TE i) (fun i => TO i) r (!s) (-k)=gW ν S (fun i => TE i) (fun i => TO i) r s k) := by
  obtain ⟨G,Lg,hG,hL,hW⟩ := wtp_family (ν:=ν) (g:=gW ν S (fun i => TE i) (fun i => TO i)) fun r => by
    rcases r with _ | ⟨⟨i,hi⟩,o⟩
    · exact ⟨1,0,wtp_one hν⟩
    · obtain ⟨hE,hO,he,ho⟩ := hT i hi
      cases o
      · exact wtp_even hν (trigAlg_pwsum hE) (TE i).continuous he
      · exact wtp_odd hν (trigAlg_pwsum hO) (TO i).continuous ho
  exact ⟨G,Lg,hG,hL,fun r => ⟨hG,fun l => (hW (r l)).cont,fun l => (hW (r l)).bound,fun b => (hW (r 2)).decay b⟩,
    fun r => (hW r).hold,fun r => (hW r).sym⟩

end
end SlabHeat3D
