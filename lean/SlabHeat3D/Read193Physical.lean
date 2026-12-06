import SlabHeat3D.Read193Cut
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)

variable (hl : 0<ℓ) {α δ : ℝ}
local notation "F" => fun n V (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) l η => totalInput V (wrappedWindow g n) (α*ε n^2) δ B η β l

private theorem seed193 {n M : ℕ} [NeZero M]
    {X : SlabCoord (Site n M) → SlabCoord (Site n M) → ℂ} {c : ℝ}
    (hc : 0≤c) (h : PairBound X c) :
    layerSize (halfSlots X)≤Real.sqrt 2*(c/2) := by
  have u := input_pair_scale h (1/2)
  rw [show ‖(1/2:ℂ)‖*c=c/2 by norm_num; ring] at u
  exact quadratic_matrix_size _ (by positivity) (input_row_mass (by positivity) u)

include scale hd aspect hg in
/-- R22 §2 on a fixed list of (119). At layer j+1, the three estimates
share an integrable frequency bound. The delay, two-old and late-time
factors tend to zero in h, n and D respectively. The mixed case on the
remaining bounded time interval still needs the local matrix argument. -/
theorem r22_193 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) (j : ℕ) :
    ∃ b : ℝ → ℝ,Integrable b ∧ (∀ η,0≤b η) ∧
      ∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,∀ η : ℝ,∀ t : Path191 (j+1),
        ∀ e : MarkLayout (layerPred j+3) (layerPred j+1),∀ c : Fin 2 → Bool,∀ u : RelativeStep,
        let x := halfSlots (F n (W n s) β l η)
        let y := v191 (W n s) B (η/n) x (j+1) t
        let read := fun h z => Real.sqrt n*
          (cLength (offset193 u (W n s) h e c z)/Real.sqrt (slabVolume n (m n)))
        (∀ h : ℝ,0≤h → elapsed193 B n (j+1)+h≤(B+1)*n → read h y≤b η*delay193 h) ∧
        (¬touchesNew e → read 0 y≤b η*oldFactor193 n) ∧
        (touchesNew e → ∀ T : ℝ,0≤T →
          read 0 (late193 (W n s) B (η/n) x j t T)≤b η*delay193 T) := by
  have hb := d.trans_le hB
  obtain ⟨E,C,ep,_,cp,decay⟩ := slab_position_decay p (show 0≤B+1 by linarith) hd
  obtain ⟨H,_,size⟩ := board190_scale a scale
  obtain ⟨w,i,wp,bound⟩ := envelope191 (m:=m) p a scale g hg ha d hB β l
  let K := cost193 ν C B (j+1)
  have kp : 0≤K := cost193_nonneg cp _ _ _
  refine ⟨fun η => K*(Real.sqrt 2*(w η/2)),((i.div_const 2).const_mul _).const_mul _,
    fun η => mul_nonneg kp (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (wp η) (by norm_num))),?_⟩
  filter_upwards [size,aspect,bound,growing_coupling_small ep H,fourth_boards p a scale]
    with n z ar g₀ small board
  obtain ⟨s,hn⟩ := board
  refine ⟨s,?_⟩
  intro η t e c u
  let x := halfSlots (F n (W n s) β l η)
  have dec := fun r (hr : r ∈ Icc (0:ℝ) ((B+1)*n)) =>
    decay n (m n) ar _ (a n) (small _ z) s r hr.1 hr.2
  have v := labelled193 p (a n) s hn hb cp dec (η/n) x (rows193 n (m n) u) c
    (j+1) (Nat.succ_pos _) t e
  have cut := fun h y => mul_le_mul_of_nonneg_left
    (offset193_le u (W n s) h e c y) (Real.sqrt_nonneg n)
  have b := mul_le_mul_of_nonneg_left (seed193 (wp η) (g₀ s η)) kp
  refine ⟨fun h hp win => (cut h _).trans (((v h hp win).1).trans
    (mul_le_mul_of_nonneg_right b (delay193_pos hp).le)),?_,?_⟩
  · intro old
    have k := (v 0 le_rfl (by simpa using elapsed193_le hb n (j+1))).2
      (fun r => le_of_not_gt (fun h => old ⟨r,h⟩))
    exact (cut 0 _).trans (k.trans (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)))
  · intro hit T ht
    exact (cut 0 _).trans ((late193_le p (a n) s (rows193 n (m n) u) hn hb cp dec
      (η/n) x j t e hit c ht).trans (mul_le_mul_of_nonneg_right b (delay193_pos ht).le))

end
end SlabHeat3D.EulerSum
