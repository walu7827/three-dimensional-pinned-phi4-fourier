import SlabHeat3D.Variance44Limit
import SlabHeat3D.Variance44Source
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
local notation "Iₙ" => fun n => Site n (m n)
local notation "Jₙ" => fun n => SlabCoord (Iₙ n)
local notation "Sqₙ" => fun n => Matrix (Jₙ n) (Jₙ n) ℂ
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s

def fullRead44 (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) (η : ℝ) (n : ℕ) :=
  if s : 3*ε n<ν^4 then read44 (W n s) ν (ε n) (B*n) (η/n)
    (F n (W n s) (η/n)) else 0

def ReadBound44 (B : ℝ) (F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n) : Prop :=
  (∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ η,‖fullRead44 p a B F η n‖≤C) ∧
  ∀ η,Tendsto (fullRead44 p a B F η) atTop (𝓝 0)

/-- R14 §5, before integrating the weights. First fix L, then exhaust the tail. -/
theorem variance44_read {B : ℝ} {F : ∀ n,Matrix (Iₙ n) (Iₙ n) ℝ → ℝ → Sqₙ n} (hb : 0<B)
    (long : LongBound44 p a B F)
    (fixed : ∀ η L,FixedWindow44 p a B η L (fun n V => F n V (η/n))) :
    ReadBound44 p a B F := by
  obtain ⟨⟨C,c,u⟩,D,d,w⟩ := long
  let cut := fun (η L : ℝ) (n : ℕ) => if s : 3*ε n<ν^4 then
    sourceRead ν 1 (ε n) (B*n) (η/n)
      (energyAppellTensor (W n s) (referenceGibbs (W n s))
        (integrated44 (W n s) (F n (W n s) (η/n)) L (η/n))) else 0
  have cmp (L : ℝ) (l : 0≤L) : ∀ᶠ n in atTop,∀ η,
      ‖fullRead44 p a B F η n-cut η L n‖≤Real.sqrt B*tailNorm44 p a B F η L n := by
    filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (L/B))] with n hn b
    intro η
    have h := (div_le_iff₀ hb).mp b
    rw [mul_comm] at h
    unfold fullRead44 cut tailNorm44
    by_cases s : 3*ε n<ν^4
    · simp only [dif_pos s]
      exact source44_tail p (a n) s _ hn hb.le l h _
    · simp [s]
  have sq := Real.sqrt_pos_of_pos hb
  constructor
  · refine ⟨Real.sqrt B*C,by positivity,?_⟩
    filter_upwards [u,cmp 0 le_rfl,eventually_gt_atTop 0] with n t b hn
    intro η
    have z : cut η 0 n=0 := by
      unfold cut
      split
      · rename_i s
        rw [←source44_full p (a n) s _ hn (by positivity) _]
        simp
      · rfl
    simpa only [z,sub_zero] using (b η).trans
      (mul_le_mul_of_nonneg_left (t η 0 le_rfl) sq.le)
  intro η
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have t : Tendsto (fun x : ℝ => 1+x) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one) tendsto_id
  have f := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/13)).comp t).const_mul D
  rw [mul_zero] at f
  obtain ⟨L,l,small⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (f.eventually_lt_const (by positivity : 0<δ/2/Real.sqrt B))).exists
  have b := isBoundedUnder_of_eventually_le (u.mono fun _ h => h η L l)
  have tail := eventually_lt_of_limsup_lt ((w η L l).trans_lt small) b
  have lim : Tendsto (cut η L) atTop (𝓝 0) := (fixed η L).2
  filter_upwards [cmp L l,tail,Metric.tendsto_nhds.mp lim (δ/2) (by positivity)] with n h r z
  rw [dist_zero_right] at z ⊢
  have g := (lt_div_iff₀ sq).mp r
  rw [mul_comm] at g
  have y := (h η).trans_lt g
  have tr := norm_add_le (fullRead44 p a B F η n-cut η L n) (cut η L n)
  rw [sub_add_cancel] at tr
  linarith

end
end SlabHeat3D.EulerSum
