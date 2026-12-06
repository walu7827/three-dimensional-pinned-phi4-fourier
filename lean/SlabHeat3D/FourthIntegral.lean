import SlabHeat3D.Return42Inputs
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- Both clauses are needed when splitting the integral in (119). -/
def Fades128 (f : ℕ → ℝ → ℂ) : Prop :=
  (∀ᶠ n in atTop,Integrable (f n)) ∧ Tendsto (fun n => ∫ η,f n η) atTop (𝓝 0)

theorem Fades128.congr {f g : ℕ → ℝ → ℂ} (h : Fades128 f)
    (e : ∀ᶠ n in atTop,∀ η,f n η=g n η) : Fades128 g := by
  have q := e.mono fun _ a => funext a
  exact ⟨(h.1.and q).mono fun _ a => a.2 ▸ a.1,
    h.2.congr' (q.mono fun _ a => congrArg (fun j => ∫ η,j η) a)⟩

theorem Fades128.add {f g : ℕ → ℝ → ℂ} (a : Fades128 f) (b : Fades128 g) :
    Fades128 (fun n η => f n η+g n η) := by
  have h := a.2.add b.2
  rw [add_zero] at h
  exact ⟨(a.1.and b.1).mono fun _ t => t.1.add t.2,
    h.congr' ((a.1.and b.1).mono fun _ t => (integral_add t.1 t.2).symm)⟩

theorem Fades128.mul {f : ℕ → ℝ → ℂ} (a : Fades128 f) {w : ℕ → ℂ} {r : ℂ}
    (b : Tendsto w atTop (𝓝 r)) : Fades128 (fun n η => w n*f n η) := by
  refine ⟨a.1.mono fun n h => h.const_mul (w n),?_⟩
  simpa only [integral_const_mul,mul_zero] using b.mul a.2

theorem fades128_of_norm {f : ℕ → ℝ → ℂ} (i : ∀ᶠ n in atTop,Integrable (f n))
    (v : Tendsto (fun n => ∫ η,‖f n η‖) atTop (𝓝 0)) : Fades128 f :=
  ⟨i,tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _) v)⟩

theorem ratio128 : Tendsto (fun n : ℕ => (n:ℂ)/(n+1)) atTop (𝓝 1) := by
  have a := (tendsto_const_nhds (x:=(1:ℂ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ))
  rw [sub_zero] at a
  apply a.congr
  intro n
  have h : (n:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp
  ring

theorem prefactor128 {ε : ℕ → ℝ} (a : ∀ n,0≤ε n) {ℓ : ℝ}
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ)) :
    Tendsto (fun n => (ε n:ℂ)^2*((n:ℂ)+1)) atTop (𝓝 (ℓ:ℂ)) := by
  have h := scale.add ((flight_coupling_limits a scale).1.pow 2)
  simp only [zero_pow (by decide : 2≠0),add_zero] at h
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr
  intro n
  simp only [Function.comp_apply,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  ring

end
end SlabHeat3D.EulerSum
