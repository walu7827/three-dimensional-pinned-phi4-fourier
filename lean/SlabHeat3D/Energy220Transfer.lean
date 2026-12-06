import SlabHeat3D.Energy220Static
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "J" => fun n => SlabCoord (Site n (m n))

open private real_norm206 from SlabHeat3D.Polar206Approx
local notation "S" => Sample205 ν 0
/-- Approximate the position exchange uniformly by trigonometric polynomials. Taking real
parts on real data preserves the error and the same band width. -/
theorem static_approx220 (p : 0<ν) : Approx205
    (comap (fun u : S => u.ε) (𝓝 0)) (fun _ => phaseDepth205) (fun _ => phaseDepth205)
    (fun u => staticExchange220 (n:=u.n) (M:=u.M) ν) (fun _ => staticExchange220 ν) := by
  let Z := fun u : S => staticExchange220 (n:=u.n) (M:=u.M) ν
  obtain ⟨C,cp,b⟩ := symbol_bound206 (static_cont220 p) (static_real220 p)
  refine ⟨⟨C,cp,Eventually.of_forall fun u => ⟨b u.n u.M,b u.n u.M⟩⟩,?_⟩
  intro δ h
  let F := fun x : PacketPoint => staticX220 ν x.2
  obtain ⟨P,a⟩ := spatial_density F (fun i j => (static_cont220 p i j).comp continuous_snd)
    (fun _ => rfl) (half_pos h)
  obtain ⟨r,w⟩ := width206 P
  refine ⟨r,Eventually.of_forall fun u => ?_⟩
  have q : ‖Z u-real_poly206 P‖≤δ := by
    apply real_norm206 _ _ h.le
    intro v
    have g := spatial_grid_error (complexStiffness (Z u)) F
      (sampled_action205 _ (static_real220 p)) P (half_pos h).le a v
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at g
  exact ⟨_,_,w u.n u.M,q,q⟩

include scale in
/-- Compare both product orders using exactly the widened (204) band.
In particular there is no (201) hypothesis on the exchange applied to the input. -/
theorem static_limit220 (η b : ℝ) {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ (s : 3*ε n<ν^4) (k : ℕ) (h : Fin (k+1))
      (x : ComplexSlots (J n) (k+1)),
      tensorEstimate201 (W n s) η x b →
        layerSize (leg194 (comm207 (energyDriftMatrix (W n s))ᵀ (staticExchange220 ν)-
          comm207 (bareSpin ν)ᵀ (staticExchange220 ν)) h x)<δ := by
  have z := static_approx220 p
  have d := drift_approx205 (ν:=ν) (R:=0)
  have q := (d.mul z).add ((z.mul d).scale (fun _ => -1) 1 zero_le_one (fun _ => by norm_num))
  simp only [neg_one_smul,←sub_eq_add_neg] at q
  filter_upwards [transfer205 (m:=m) p a scale q η b hδ] with n v
  intro s k h x hx
  exact v s 0 ⟨le_rfl,le_rfl⟩ k h x hx

end
end SlabHeat3D.EulerSum
