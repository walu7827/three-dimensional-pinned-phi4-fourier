import SlabHeat3D.Macro190Single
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

include scale hd aspect hg hl in
/-- R21 (187) for one fixed list of (119). The constants can depend
on the list. Each occurrence of a packet carries the original n/N. -/
theorem total190 (ha : 0<α) (d : 0<δ) (hB : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (inv : MatchesTime ℓ B β)
    (l : List (FixedProduct (ℓ*B))) :
    ∃ C : ℝ,0≤C ∧ ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,densityCut n≤B*n ∧ ∀ s : 3*ε n<ν^4,
        Bounds190 p (a n) s B C (e n) (F n (W n s) β l) := by
  induction l with
  | nil =>
    simpa only [totalInput,bulkSumInput,List.map_nil,List.sum_nil,smul_zero,add_zero] using
      face190 (m:=m) p a scale hd aspect ha d hB
  | cons u l ih =>
    obtain ⟨C,cp,e,z,r⟩ := ih
    obtain ⟨E,ep,f,y,t⟩ := packet190 p a scale hd aspect g hg hl (d.trans_le hB) β inv u
    have lim := (z.max y).const_mul 2
    rw [max_self,mul_zero] at lim
    refine ⟨2*max C E,by positivity,_,lim,?_⟩
    filter_upwards [r,t,eventually_gt_atTop 0] with n h v hn
    refine ⟨h.1,fun s => ?_⟩
    have q : ‖(n:ℂ)/(n+1)‖≤1 := by
      rw [norm_div,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)),
        abs_of_pos (by positivity : 0<(n:ℝ)+1)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have eq : F n (W n s) β (u::l)=fun η => F n (W n s) β l η+
        ((n:ℂ)/(n+1)) • (β u η • productInput (W n s) (wrappedWindow g n) B η u) := by
      funext η
      simp only [totalInput,bulkSumInput,List.map_cons,List.sum_cons,smul_add]
      abel
    dsimp only at eq
    rw [eq]
    exact (h.2 s).mix p (a n) s hn (d.le.trans hB) cp ep (v s) _ q

end
end SlabHeat3D.EulerSum
