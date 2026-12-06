import SlabHeat3D.MeanFamily
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 8192
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
local notation "Rootₙ" => fun n => Matrix (Iₙ n) (Iₙ n) ℝ

/-- The two inputs needed from (51) after applying (94)–(96).
Frequency domination and the fixed-frequency limit have different quantifiers. -/
def Reads151 (W : ∀ n : ℕ,Rootₙ n) (ν : ℝ) (e : ℕ → ℝ) (B : ℝ) (A : ∀ n : ℕ,ℝ → Sqₙ n) : Prop :=
  (∃ d : ℝ,0≤d ∧ ∀ᶠ n in atTop,∀ η,PairBound (A n η) d) ∧
  ∀ η,∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) B),
    Tendsto (fun n => rms44 (mixed151 (W n) ν (e n) (n*t) (A n η))) atTop (𝓝 0)

variable {ν B : ℝ} {e : ℕ → ℝ}

theorem Reads151.zero {W : ∀ n : ℕ,Rootₙ n} : Reads151 (m:=m) W ν e B (fun _ _ => 0) := by
  unfold Reads151
  constructor
  · exact ⟨0,le_rfl,Eventually.of_forall fun _ _ x y => by simp [cPair]⟩
  intro η
  apply Eventually.of_forall
  intro t
  have z (n) : moveRows44 (0 : Sqₙ n)=0 := rfl
  simp [mixed151,pairBoard44,z,rms44,cLength,cMass]

theorem Reads151.add {W : ∀ n : ℕ,Rootₙ n} {A Y : ∀ n : ℕ,ℝ → Sqₙ n}
    (x : Reads151 (m:=m) W ν e B A) (y : Reads151 (m:=m) W ν e B Y) :
    Reads151 (m:=m) W ν e B (fun n η => A n η+Y n η) := by
  unfold Reads151 at x y ⊢
  obtain ⟨⟨d,k,u⟩,v⟩ := x
  obtain ⟨⟨f,l,r⟩,z⟩ := y
  refine ⟨⟨d+f,add_nonneg k l,(u.and r).mono fun _ h η => return_pair_add (h.1 η) (h.2 η)⟩,?_⟩
  intro η
  filter_upwards [v η,z η] with t b c
  have q := b.add c
  rw [add_zero] at q
  exact squeeze_zero (fun n => rms44_nonneg (mixed151 (W n) ν (e n) (n*t) (A n η+Y n η)))
    (fun n => mixed151_add (W n) ν (e n) (n*t) (A n η) (Y n η)) q

theorem Reads151.smul {W : ∀ n : ℕ,Rootₙ n} {A : ∀ n : ℕ,ℝ → Sqₙ n}
    (x : Reads151 (m:=m) W ν e B A) (c : ℕ → ℝ → ℂ) {L : ℝ}
    (k : 0≤L) (h : ∀ᶠ n in atTop,∀ η,‖c n η‖≤L) :
    Reads151 (m:=m) W ν e B (fun n η => c n η • A n η) := by
  unfold Reads151 at x ⊢
  obtain ⟨⟨d,b,u⟩,v⟩ := x
  refine ⟨⟨L*d,mul_nonneg k b,?_⟩,?_⟩
  · filter_upwards [u,h] with n g w
    intro η
    exact matrix_pair_mono (A:=c n η • A n η) (input_pair_scale (g η) _)
      (mul_le_mul_of_nonneg_right (w η) b)
  intro η
  filter_upwards [v η] with t g
  have q := g.const_mul L
  rw [mul_zero] at q
  refine squeeze_zero' (Eventually.of_forall fun n => rms44_nonneg
    (mixed151 (W n) ν (e n) (n*t) (c n η • A n η))) ?_ q
  filter_upwards [h] with n b
  rw [mixed151_smul]
  exact mul_le_mul_of_nonneg_right (b η) (rms44_nonneg _)

end
end SlabHeat3D.EulerSum
