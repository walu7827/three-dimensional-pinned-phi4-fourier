import SlabHeat3D.Crossing233Bound
import SlabHeat3D.Crossing233Read
import SlabHeat3D.Crossing233Endpoints
import SlabHeat3D.Return227Physical
import SlabHeat3D.Crossing233Bath
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ}

theorem continuous_flux233 (p : 0<ν) (a : 0<ε) (hn : 0<n) :
    ContinuousOn (fun t => flux233 n M ν ε (t/ε^2)) (Ioi 0) := by
  let f := fun t => flux233 n M ν ε (t/ε^2)
  let g := fun t => √(t*f t)
  have c : ContinuousOn g (Ioi 0) := by
    intro t ht
    have pt : 0<t := ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    have l : Tendsto (fun u => √(|u-t|/2)) (𝓝[Ioi 0] t) (𝓝 0) := by
      simpa using (((tendsto_nhdsWithin_of_tendsto_nhds
        (s:=Ioi 0) (tendsto_id (x:=𝓝 t))).sub_const t).abs.div_const 2).sqrt
    refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ l
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h := flux233_modulus (M:=M) p a.le hn (c:=1/ε^2) (by positivity) pt
      (show 0<u from hu)
    rw [show 1/ε^2*u=u/ε^2 by ring,show 1/ε^2*t=t/ε^2 by ring] at h
    rw [Real.dist_eq]
    exact h
  refine ((c.pow 2).div continuousOn_id (fun t ht => (show 0<t from ht).ne')).congr ?_
  intro t ht
  have z : 0<t := ht
  have b : 0≤f t := (flux233_eq (M:=M) p a.le hn (show 0<t/ε^2 by positivity)).2.1
  change f t=√(t*f t)^2/t
  rw [Real.sq_sqrt (mul_nonneg z.le b),mul_div_cancel_left₀ _ z.ne']

section

open PacketTopology EulerSum
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ) {u v B : ℝ}
local notation "W" => fun n (s : 3*ε n<ν^4) => hartreeEnergyRoot n (m n) p zero_le_one (a n) s
local notation "V" => fun n t => flux233 n (m n) ν (ε n) (t/ε n^2)

local notation "free" => bathAverage ν (freeExit ν ℓ)
local notation "driven" => bathAverage ν (drivenExit ν ℓ (drivenSourceField p ℓ B))

def harmonicScaled233 (n : ℕ) (t : ℝ) : ℂ :=
  if s : 3*ε n<ν^4 then harmonicFlux233 (W n s) (t/ε n^2) else 0
local notation "H" => harmonicScaled233 (m:=m) p a

include scale hl in
theorem scaled233 :
    ∀ᶠ n in atTop, (ContinuousOn (H n) (Ioi 0) ∧ ∀ t : ℝ, 0<t → ‖H n t‖≤1) ∧
      ContinuousOn (V n) (Ioi 0) ∧ (∀ t : ℝ, 0<t → V n t ∈ Icc (0:ℝ) (1/2)) ∧
      ∀ s : ℝ, 0<s → ∀ t : ℝ, 0<t → |√(t*V n t)-√(s*V n s)| ≤ √(|t-s|/2) := by
  filter_upwards [fourth_boards p a scale,positive152 a scale hl] with n k j
  have b : ∀ t : ℝ, 0<t → 0<t/ε n^2 := fun t ht => by positivity
  refine ⟨?_,continuous_flux233 p j k.2,fun t ht => (flux233_eq p (a n) k.2 (b t ht)).2,?_⟩
  · rw [show H n=(fun t => harmonicFlux233 (W n k.1) (t/ε n^2)) from
      funext fun t => by simp only [harmonicScaled233,dif_pos k.1] ]
    have c := continuous_tent233 (continuous_harmonic233 (W n k.1))
    exact ⟨(continuousOn_const (c:=(1/2:ℂ))).sub (c.comp (continuousOn_id.div_const _) (fun t ht => b t ht)),
      fun t ht => harmonic_norm233 p (a n) k.1 _ (b t ht)⟩
  · intro s hs t ht
    have mod := flux233_modulus (M:=m n) p (a n) k.2 (c:=1/ε n^2) (by positivity) hs ht
    rw [show 1/ε n^2*t=t/ε n^2 by ring,show 1/ε n^2*s=s/ε n^2 by ring] at mod
    exact mod
end

end
end SlabHeat3D
